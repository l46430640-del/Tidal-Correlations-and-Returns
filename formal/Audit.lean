import Tidal
import Lean

/-!
Check private and public declarations, including their dependencies.
Adapted from the MIT-licensed ERA-STATISTICS-FORMAL axiom audit.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  for project in [`Tidal, `BianchiIX] do
    -- Equation lemmas can be emitted outside the library namespace, or
    -- emitted by several modules that unfold the same definition.
    let mut names : NameSet := {}
    let mut count : Nat := 0
    for m in env.header.moduleNames, data in env.header.moduleData do
      unless project.isPrefixOf m do continue
      for info in data.constants do
        let name := info.name
        if names.contains name then continue
        names := names.insert name
        if info.isTheorem then count := count + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on {ax}"
    if count == 0 then throwError "Nothing in {project} was checked"
    logInfo m!"{project}: {names.toList.length} declarations ({count} theorem declarations, including generated ones)."

-- Axiom reports do not detect a new hypothesis. Check the public conclusions too.
example : Tidal.Weaver.Existence := Tidal.AreaWave.existence

open Set MeasureTheory Tidal Tidal.Letter Tidal.Selection Tidal.Data in
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S) ∧ ∀ c, ∃ p : Letter.Family δ d C σ l c u D,
            p.Complete (fun j => Recurrence.power j) :=
  Letter.exists_full_letter hδ

-- The same preselected histories must serve every ordered pair of rates.
open Set MeasureTheory Tidal Tidal.Letter Tidal.Selection Tidal.Data in
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∃ N : Assembly δ d C σ u S,
          (∀ l, MeasurableSet (N.changes l) ∧ N.changes l ⊆ Ioi (0:ℝ) ∧ RightFull (N.changes l)) ∧
          (∀ c l, (N.model c l).Complete (fun j => Recurrence.power j)) ∧
          (∀ c l m x y, N.Copies c l m x y) ∧ N.Ordinary (fun j => Recurrence.power j) ∧
           N.Percentiles ∧ N.Distribution ∧ N.Information ∧
          (∀ l B, ∀ η > 0, N.Forecast l B η) ∧ N.OnePair ∧
          N.Budgets ∧ N.Frontier ∧ N.Threshold ∧ N.Minimax ∧ N.Delay ∧ N.Upper ∧
          N.Marginal ∧ N.Refined ∧ N.Lower ∧ N.Paired ∧ N.ExactLoss ∧ N.TripleLoss ∧ N.Fork ∧ N.Priority ∧
          N.Bracket ∧ N.Distance ∧ N.Obstruction ∧ N.Targets ∧ N.Joint ∧ N.Universal ∧ N.Autonomous ∧ N.Guessing ∧
          N.Optimal ∧ N.ForecastLaw ∧ N.SharpLoss ∧
          N.Replay ∧ N.Unavoidable ∧ N.MemoryLimit ∧ N.Recorded ∧ N.Storage ∧
          N.Digital ∧ N.Simulation ∧ N.Emulation ∧ N.Equivalent ∧ N.Automatic ∧
          N.ComparisonBounds ∧ N.Bands ∧ N.Slope ∧
          (∀ α ∈ Ioo (0:ℝ) (1/2), N.Allowance 1 α) ∧ N.Allowance 1 (1/100) ∧ N.Steps ∧ N.Readout ∧
          (∀ l i, Sensor.Exposed (N.west l) i (Real.pi/2) ∧
            Sensor.Exposed (N.east l) i (3*Real.pi/2)) ∧
          N.Ambiguity (fun j => Recurrence.power j) ∧ N.Risks ∧ N.Exceptions ∧ N.Slips ∧
          N.Alarms ∧ N.Patterns ∧ N.Precision ∧ N.Limits ∧ N.Timings ∧ N.Lag ∧
          ∃ (E : Set ℝ) (he : E ⊆ S), IsCompact E ∧ 0 < volume E ∧ Echo.Thick E ∧
            Echo.Uniform E (Selection.record u) ∧ N.Comparison E he := by
  obtain ⟨d,C,h⟩ := Letter.exists_assembled_letter hδ
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,ha,hr,S,hm,hs,hv,N,h,he⟩ := h A
  exact ⟨u,σ,hu,ha,hr,S,hm,hs,hv,N,h.full,h.complete,h.copies,h.ordinary,h.percentiles,
    h.distribution,h.information,h.forecast,h.early,h.budgets,h.frontier,h.threshold,h.minimax,
    h.delay,h.upper,h.marginal,h.refined,h.lower,h.paired,h.exactLoss,h.tripleLoss,h.fork,h.priority,
    h.bracket,h.distance,h.obstruction,h.dates,h.jointRule,h.universal,h.autonomous,h.guessing,
    h.optimal,h.forecastLaw,h.sharpLoss,h.replay,h.unavoidable,h.memory,h.recorded,h.storage,h.digital,h.simulation,h.emulation,
    h.equivalent,h.automatic,h.alternatives,h.bands,h.slope,h.allowance,h.percent,h.steps,h.readout,h.sharp,
    h.ambiguity,h.risks,h.exceptions,h.slips,h.alarms,h.patterns,h.counts,h.limits,
    h.timings,h.lag,he⟩

-- The physical observations can be made at arbitrary points of each
-- window. Both integer readouts agree at every coarser precision too.
open Set Filter Real MeasureTheory Tidal Tidal.Letter BianchiIX in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) {β : ℝ} (hb : β ∈ Ioo 0 Entropy.h) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let x : S := ⟨l,hl⟩
      ∃ D ⊆ N.changes x, MeasurableSet D ∧ RightFull D ∧ ∀ B : ℝ, ∀ η > (0:ℝ),
        ∀ᶠ a in atTop, ∀ ε, ε = 0 ∨ ε ∈ D → ∀ z X Y, (N.model z x).Images η B ε a X Y →
          ∀ j ≤ Grid.places 10 (exp (β*a)),
            Grid.display 10 j X = Grid.display 10 j (gaussMap^[a] (Selection.record u l)) ∧
            Grid.display 10 j Y = Grid.display 10 j (gaussMap^[a] (Selection.record u (N.rate x ε))) :=
  h.digital.images (by decide : 1 < 10) hb

-- Known amplitude: equality of feasible sets, not only estimates
-- of their infima, for every lead and even at zero tolerance.
open Set Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (R w : ℕ) (hR : 1 < R) (α : ℝ) (ha : 0 ≤ α) :
    N.feasible R w α = N.archived R w id α ∧
    ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
      N.feasible R w α = N.atPair R w r t α :=
  h.equivalent R hR w α ha

-- Formula (19), including the two limits defining the observable,
-- the closed score test and the strict price for the two extremes.
open Set Filter Topology Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (l : S)
    (L : Logbook (u 0) C (Selection.record u l)) :
    let score := fun i => phase.real (Fresh.spell Balance.signature (2*i)) +
      phase.real (Fresh.spell Balance.signature (2*i+1))
    (∀ i : ℕ, 0 < i → ∃ F : ℕ → ℝ,
      (∀ m, Tendsto (Balance.samplePrice L m i) atTop (𝓝 (F m))) ∧
      Tendsto F atTop (𝓝 (score i))) ∧
    ∀ α ∈ Ioo (0:ℝ) (1/2), ∃ j, IsLeast {i : ℕ | 0 < i ∧ score i ≤ α} j ∧
      ∀ w R : ℕ, 1 < R →
        N.independent R w α = Ioi (2*((w:ℝ)+j)) ∧
        ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
          N.atPair R w r t α = Ioi (2*((w:ℝ)+j)) := by
  obtain ⟨hm,hp⟩ := h.toAligned.observedPrice h.forecastLaw l L
  refine ⟨hm,fun α ha => ?_⟩
  obtain ⟨j,hj,he⟩ := hp α ha
  refine ⟨j,hj,fun w R hR => ?_⟩
  obtain ⟨_,hi,_,_,hl⟩ := he w R hR
  exact ⟨hi,hl⟩

-- At every offset the very same rule realizes the exact upper
-- densities for both failure conventions, including the right endpoint.
open Set Filter Topology MeasureTheory Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) :
    ∃ J, ∀ w j : ℕ, 0 < j → ∀ c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)),
      ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ round : Bool,
      let p := Bell.price c b
      let P := Bell.only R round (Balance.rule j w J p)
      ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S,
        let D := N.defeated (fun _ => Bell.current R p P) w ⟨l,hl⟩
        let U := {ε | N.Punctual P R w p ⟨l,hl⟩ ε}ᶜ
        D ⊆ U ∧ ∀ A : Set ℝ, D ⊆ A → A ⊆ U →
          limsup (fun r => volume.real (Ioo 0 r ∩ A)/r) (𝓝[>] (0:ℝ)) = Warning.error j :=
  h.toAligned.attainedDensity h.optimal h.sharpLoss

-- At a fixed budget the frequency itself controls the optimal error.
open Set Filter Topology Real Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w j : ℕ) (c : ℝ)
    (hR : 1 < R) (hj : 0 < j) (hc : c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)))
    (b : ℕ → Bool) (hb : Assembly.FromBits b) :
    ∃ F > (0:ℝ), Tendsto (Spelling.frequency b Spelling.alternating (2*j-1)) atTop (𝓝 F) ∧
      max (2/5*F) (1/2*exp (-Spelling.rate*j)) ≤ N.errorFloor R w c ∧
      N.errorFloor R w c ≤ N.blindError R w c ∧ N.blindError R w c ≤ N.localError R w c ∧
      N.localError R w c ≤ min (7/10*F) (0.92*exp (-Spelling.rate*j)) :=
  h.toAligned.measured h.guessing h.alternatives h.bands hb hR hj hc

-- An interval in terms of an observed frequency, including its upper endpoint.
open Set Filter Topology Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (j : ℕ) (hj : 2 ≤ j)
    (b : ℕ → Bool) (hb : Assembly.FromBits b) :
    ∃ F > (0:ℝ), Tendsto (Spelling.frequency b Spelling.alternating (2*j-1)) atTop (𝓝 F) ∧
      ∀ α ∈ Icc (7/10*F) F, ∀ w : ℕ, ∀ R : ℕ, 1 < R →
        N.independent R w α = Ioi (2*((w:ℝ)+j)) ∧
        ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
          N.atPair R w r t α = Ioi (2*((w:ℝ)+j)) := by
  obtain ⟨F,hF,ht,he⟩ := h.steps.measured hb hj
  refine ⟨F,hF,ht,fun α ha w R hR => ?_⟩
  obtain ⟨_,hi,_,_,hp⟩ := he α ha w R hR
  exact ⟨hi,hp⟩

-- At fixed coefficient the current pair alone replaces an archive
-- with the amplitude and prescribed launches, across any two radices.
open Set Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w : ℕ) (c α : ℝ) (hR : 1 < R)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (hc : c ∈ N.atPair R (w+1) x y α) :
    ∃ β ∈ Ioo (0:ℝ) (α/2), ∀ T : ℕ, 1 < T → c ∈ N.independent T w β := by
  have hi := (Assembly.instruments h.equivalent hR ha.1.le (w+1)).2.2.2.2 x y
  exact h.forecastLaw.gain hR ha hi hc (by push_cast; linarith)

open Set Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w : ℕ) (c : ℝ) (hR : 1 < R)
    (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (hc : c ∈ N.atPair R (w+1) x y (1/100)) :
    ∃ β ∈ Ioo (0:ℝ) (1/100), ∀ T : ℕ, 1 < T → c ∈ N.independent T w β := by
  obtain ⟨β,hβ,hu,_⟩ := h.percent.from_pair h.equivalent hR (by norm_num) hc
  exact ⟨β,hβ,hu⟩

-- The boundary is excluded even with a single prescribed pair.
open Set Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w : ℕ) (hR : 1 < R)
    (x : Rider (Data.first d)) (y : Rider (Data.second d)) :
    N.independent R w (1/5) = Ioi (2*w+4:ℝ) ∧ N.atPair R w x y (1/5) = Ioi (2*w+4:ℝ) := by
  obtain ⟨_,hi,_,_,hp⟩ := h.steps.fifth w R hR
  exact ⟨hi,hp x y⟩

open Set Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w : ℕ) (hR : 1 < R)
    (x : Rider (Data.first d)) (y : Rider (Data.second d)) :
    N.independent R w (1/100) = Ioi (2*w+10:ℝ) ∧ N.atPair R w x y (1/100) = Ioi (2*w+10:ℝ) := by
  obtain ⟨_,hi,_,_,hp⟩ := h.forecastLaw.percent w R hR
  exact ⟨hi,hp x y⟩

-- Exact open interval and uniform scale for every intermediate instrument.
open Set Real Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w : ℕ) (hR : 1 < R)
    (α : ℝ) (ha : α ∈ Ioo (0:ℝ) (1/2)) (F : Set ℝ) (hf : N.Prices R w α F) :
    F = Ioi (2*((w:ℝ)+Balance.index α)) ∧
    sInf F-2*w-2*log (1/α)/Spelling.rate ∈ Icc (-1.21:ℝ) 1.41 :=
  ⟨h.forecastLaw.prices hR ha hf,h.forecastLaw.remainder hR ha hf⟩

-- The eastern launch is fixed before taking almost every base;
-- the western launch may be selected afterwards.
open Set Filter Topology MeasureTheory Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (R w j : ℕ) (c : ℝ)
    (hR : 1 < R) (hj : 0 < j) (hc : c ≤ 2*((w:ℝ)+j+1))
    (b : ℕ → Bool) (hb : Assembly.FromBits b) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b j) atTop (𝓝 F) ∧
      ∀ B p, (∀ᶠ a in atTop, p a ≤ Bell.price c B a) →
        ∀ (P : Assembly.Recorder R p) (t : Rider (Data.second d)),
          ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ r : Rider (Data.first d),
            ∃ᶠ y in 𝓝[>] (0:ℝ), ENNReal.ofReal (2/5*F*y) ≤ volume (Ioo 0 y ∩ N.lostAt P w ⟨l,hl⟩ r t) :=
  h.recorded.measured hb hR hj hc

open Set Filter Topology Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (R w j : ℕ) (c : ℝ)
    (hR : 1 < R) (hj : 0 < j) (hc : c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)))
    (b : ℕ → Bool) (hb : Assembly.FromBits b) (info : ℝ → ℝ) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b j) atTop (𝓝 F) ∧
      2/5*F ≤ N.archiveError R w id c ∧ N.archiveError R w id c ≤ N.archiveError R w info c ∧
        N.archiveError R w info c ≤ N.blindError R w c ∧ N.blindError R w c ≤ 11/10*F :=
  h.storage.measured hb hR hj hc info

-- At the critical tolerance the lower price is excluded, and the
-- minimum loss on each price interval includes the right endpoint.
open Set Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w j : ℕ) (hR : 1 < R) (hj : 0 < j) :
    N.independent R w (Warning.error j) = Ioi (2*((w:ℝ)+j)) ∧
    (∀ info, N.archived R w info (Warning.error j) = Ioi (2*((w:ℝ)+j))) ∧
    ∀ c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)),
    ∀ α ∈ Ioo (0:ℝ) (1/2), ∀ F : Set ℝ,
      N.independent R w α ⊆ F → F ⊆ N.feasible R w α →
        (c ∈ F ↔ Warning.error j ≤ α) := by
  obtain ⟨_,hi,_,ha,_⟩ := h.forecastLaw.critical hj w R hR
  exact ⟨hi,ha,fun _ hc _ hα _ hl hu => h.forecastLaw.minimum hR hj hc hα ⟨hl,hu⟩⟩

-- The remainder, the one-percent price and the observed rate in Theorem 21.
open Set Filter Topology Real Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {f : ℕ → ℕ → ℝ} (h : N.Evidence f) (R w : ℕ) (α : ℝ)
    (hR : 1 < R) (hα : α ∈ Ioo (0:ℝ) (1/2)) :
    ∃ κ ∈ Ioo (0.92735:ℝ) 0.92743,
      N.cost R w α-2*w-2*log (1/α)/κ ∈ Icc (-1.21:ℝ) 1.41 ∧
      N.blindCost R w α-2*w-2*log (1/α)/κ ∈ Icc (-1.21:ℝ) 1.41 ∧
      N.localCost R w α-2*w-2*log (1/α)/κ ∈ Icc (-1.21:ℝ) 1.41 ∧
      (∀ info, N.archiveCost R w info α-2*w-2*log (1/α)/κ ∈ Icc (-1.21:ℝ) 1.41) ∧
      N.independent R w (1/100) = Ioi (2*w+10:ℝ) ∧
      (∀ info, N.archived R w info (1/100) = Ioi (2*w+10:ℝ)) ∧
      ∀ b, Assembly.FromBits b →
        Tendsto (fun n : ℕ => log n/Alternation.longest b n) atTop (𝓝 κ) ∧
        (∀ k, ∃ F > (0:ℝ), Tendsto (Spelling.frequency b Spelling.alternating (2*k-1)) atTop (𝓝 F)) ∧
        Tendsto (fun k : ℕ => -log (limUnder atTop (Spelling.frequency b Spelling.alternating (2*k-1)))/k) atTop (𝓝 κ) := by
  obtain ⟨hc,hl,hb,ha,_⟩ := Assembly.instruments h.equivalent hR hα.1.le w
  have hr := fun {F} (hf : N.Prices R w α F) => h.forecastLaw.remainder hR hα hf
  obtain ⟨_,hi,_,ht,_⟩ := h.forecastLaw.percent w R hR
  exact ⟨_,Alternation.digits,hr hc,hr hb,hr hl,fun i => hr (ha i),hi,ht,fun _ h' =>
    ⟨h'.2.2,fun k => ⟨_,Spelling.stationary_pos k,h'.1.1 k⟩,h'.1.2.1⟩⟩

-- Even at zero lead the same positive fraction defeats every launch.
open Set Filter Topology Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (c : ℝ) :
    ∃ ρ > (0:ℝ), ∀ R : ℕ, 1 < R → ∀ b,
      (∀ P, N.Loss (fun ε => Online.run P R ε (Cluster.budget c b ε)) 0 ρ) ∧
      ∀ p, (∀ᶠ a in atTop, p a ≤ Bell.price c b a) →
        ∀ P, N.Loss (fun _ => Bell.current R p P) 0 ρ := by
  obtain ⟨ρ,hρ,hh⟩ := h.unavoidable.bounded c
  exact ⟨ρ,hρ,fun R hR => hh R hR 0⟩

-- One calibration for every lead, offset and surplus schedule.
open Set Filter Topology MeasureTheory Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ J, Bell.Reliable (u 0) C (Data.margin d) B η J ∧ N.Offers B η J ∧
      ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ b : ℝ, ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
        ∃ V ⊆ N.changes ⟨l,hl⟩, MeasurableSet V ∧ RightFull V ∧
          ∀ w, ∀ᶠ ε in 𝓝[V] 0, N.Supplied B η J w (Bell.drifting f b) ⟨l,hl⟩ ε :=
  h.universal B η hη

-- Even when given the amplitude, the length date and both full digital histories.
open Set Filter Topology MeasureTheory Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) (R : ℕ) (hR : 1 < R)
    (f : ℕ → ℝ) {c : ℝ} (hf : ∀ᶠ a in atTop, f a ≤ c) (b : ℝ) (q k : ℕ)
    (P : Assembly.ArchiveList R (Bell.drifting f b) (Fin q)) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ ρ > (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ N.missedList P k ⟨l,hl⟩) := by
  refine h.memory R hR _ c b ?_ (Fin q) inferInstance P k
  filter_upwards [hf] with a ha
  unfold Bell.drifting Bell.price
  gcongr
  exact (Real.log_pos (Resolution.log_count a)).le

-- With rising surplus one fixed test needs only the current readings.
open Set Filter Topology MeasureTheory Tidal Tidal.Letter in
example {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
    {v : ℕ → ℕ → ℝ} (h : N.Evidence v) :
    ∃ J, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
      ∀ b : ℝ, ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
        ∃ V ⊆ N.changes a, MeasurableSet V ∧ RightFull V ∧
          ∀ w, ∀ᶠ ε in 𝓝[V] 0, ∀ R : ℕ, 1 < R → ∀ round, let p := Bell.drifting f b
            N.Unscheduled (Assembly.chime J R round p) R w p a ε :=
  h.automatic

-- Main results of the long article, with physical parameters and the
-- order of selection of exceptional sets and perturbations made explicit.
section LongArticle
open Set Filter Topology MeasureTheory Tidal Real
open Tidal.Turn Tidal.Geometry Tidal.Quadrature Tidal.Weaver

variable {R ω c θ K A T x C : ℝ} {v : Flux.Screen}
  {b : Marked.Base} {s f : Model} {o : Orbit}

example (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (hK : 0 < K) (hb : Regularity.Start (2*π/ω) b) (c θ : ℝ) :
    ∃! s, Radial.Realizes R ω v c θ K b s :=
  Radial.wellposed hR hω hn ha hK hb c θ

example {w : Flux.Screen} {d U : ℝ}
    (hs : Radial.Realizes R ω v c θ K b s) (hf : Radial.Realizes R ω w c d K b f)
    (hR : 0 < R) (hω : 0 < ω)
    (hn : 0 < v 2) (hm : 0 < w 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0) (hb : w 0 ≠ 0 ∨ w 1 ≠ 0)
    (he : s.physical (T,x) = f.physical (U,x)) : T = U ∧ s = f :=
  Radial.one_reading hs hf hR hω hn hm ha hb he

example {κ : ℝ} (h : Returns.Initial s o κ c θ) (T : ℝ) :
    ∃ D : Finset (AddCircle s.P), D.card ≤ 6 ∧ ∀ x : ℝ, (x : AddCircle s.P) ∉ D →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (s.scalar q).re) (T,x),
        fderiv ℝ (fun q => (s.scalar q).im) (T,x)] :=
  SliceRank.physical h T

example {d : ℝ} (h : FreeFall.Interior s f d) :
    ∃ E ≥ s.A, ∀ T > E, ∃ D : Finset ℝ, D.card ≤ 6 ∧
      ∀ x ∈ Insertion.large s.P (FreeFall.inset s.P d), x ∉ D →
        LinearIndependent ℝ ![fderiv ℝ (fun q => (f.scalar q).re) (T,x),
          fderiv ℝ (fun q => (f.scalar q).im) (T,x)] :=
  h.slices

example {D : Set (ℝ × ℝ × Flux.Screen)} (hd : IsCompact D)
    (hv : ∀ d ∈ D, 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 2 ∧ (d.2.2 0 ≠ 0 ∨ d.2.2 1 ≠ 0)) :
    ∃ a > (0:ℝ), ∃ l > (0:ℝ), ∀ᶠ T in atTop,
    ∀ R ω v, (R,ω,v) ∈ D → ∀ c θ K b s, Radial.Realizes R ω v c θ K b s → ∀ x,
      a*T^2 ≤ Model.R (T,x)^6*‖s.scalar (T,x)‖/(K^4*ω^2) ∧
      exp (l*√T) ≤ Replica.left s x T^8*‖s.scalar (T,x)‖^3/(K^4*ω^8*T^8) :=
  Radial.compact hd hv

open Tidal.FreeFall

example (hR : 0 < R) (hω : 0 < ω) :
    ∀ᵐ v : Flux.Screen ∂volume, 0 < v 2 →
    ∃ o : Orbit, o.a = 0 ∧ State.chart o 0 = Radial.chart R ω v ∧
    ∃ C ≥ 1, Generic.Survey o C ∧
    ∀ c θ K b, 0 < K → Regularity.Start (2*π/ω) b →
      ∃ s, Radial.Realizes R ω v c θ K b s ∧ Radial.History s o c θ ω ∧
        Returns.Statistics s (Returns.base o (log ω) c θ) C ∧ Periods.finiteTravel s ∧
        (∀ μ, ∀ᵐ q ∂volume, Oscillates s μ q ∧
          Tetrad.Typical s (Returns.base o (log ω) c θ) C μ q) ∧
        ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
          Preserve.Covers s (X := fun _ => s.g) (fun _ => s.solution) hY (fun _ => s.g) U :=
  Radial.population hR hω

example (hR : 0 < R) (hω : 0 < ω) :
    ∀ᵐ v : Ribbon.Datum ∂volume, 0 < v 1 → Radial.Laws R ω ![0,v 0,v 1,v 2] :=
  Radial.zeros hR hω

example (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (hK : 0 < K) (hb : Regularity.Start (2*π/ω) b) (c θ : ℝ) :
    ∃ s o, Radial.Realizes R ω v c θ K b s ∧ Radial.History s o c θ ω ∧
      ∃ (X Y : ℕ → World) (U : ℕ → Set ℝ), ∃ (hX : ∀ n, Solution s.P (X n))
        (hY : ∀ n, Solution s.P (Y n)),
        (∀ n, Arrivals.Typical (change s (hX n))) ∧ Universal.Family s hX hY X U ∧
        ∀ S f, Arrivals.Request S f → ∃ u : ℕ → ℕ, StrictMono u ∧
          Preserve.Outcome s (X := X ∘ u) (Y := Y ∘ u) (fun n => hX (u n))
            (fun n => hY (u n)) (X ∘ u) (U ∘ u) S f ∧
        ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P →
          Universal.Rich s (Y := Y ∘ u) (fun n => hY (u n)) (X ∘ u) (U ∘ u) x :=
  Radial.existence hR hω hn ha hK hb c θ

example {κ : ℝ} (h : Returns.Initial s o κ c θ) (hs : Generic.Survey o C) :
    ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
    Universal.Family s (X := fun _ => s.g) (fun _ => s.solution) hY (fun _ => s.g) U ∧
    ∀ S f, Arrivals.Request S f → ∃ u : ℕ → ℕ, StrictMono u ∧
      Preserve.Outcome s (X := fun _ => s.g) (Y := Y ∘ u) (fun _ => s.solution)
        (fun n => hY (u n)) (fun _ => s.g) (U ∘ u) S f ∧
        ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P →
          Universal.Rich s (Y := Y ∘ u) (fun n => hY (u n)) (fun _ => s.g) (U ∘ u) x :=
  Preserve.original h hs

example (h : Homogeneous.Branch s.P s.g) :
    ∃ (Z Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
      (∀ n, Insertion.Source s.P (Z n)) ∧
      Universal.Family s (X := fun _ => s.g) (fun _ => s.solution) hY Z U ∧
      ∀ S f, Arrivals.Request S f → ∃ u : ℕ → ℕ, StrictMono u ∧
        Preserve.Outcome s (X := fun _ => s.g) (Y := Y ∘ u) (fun _ => s.solution)
          (fun n => hY (u n)) (Z ∘ u) (U ∘ u) S f ∧
        ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P →
          Universal.Rich s (Y := Y ∘ u) (fun n => hY (u n)) (Z ∘ u) (U ∘ u) x :=
  Preserve.starting h

open Tidal.Arrivals Tidal.Pilot

example {Y X Z : ℕ → World} {U : ℕ → Set ℝ}
    {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
    (h : Universal.Family s hX hY Z U) :
    ∃ a : Universal.Audience s.P, ∀ (I : ℕ → Set ℝ) (F : ℕ → ℝ → ℝ),
    (∀ j, Request (I j) (F j)) → ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∀ M : ℕ → ℝ,
    ∀ J : ℕ → Set ℝ, (∀ j, IsClosed (J j) ∧ ContinuousOn (Prescription.tag (I j) (F j)) (J j)) →
    ∀ b : ℕ → ℕ, ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) I F δ M ∧
      ∀ j, b j ≤ u j ∧
        (∀ x ∈ a.normal (u j), x ∈ J j → Standing (change s (hY (u j))) (Z (u j))
          (U (u j)) (I j) (F j) (Arrivals.error δ j) x) ∧
        ∀ μ, ∀ q ∈ a.launch (u j) μ, label (change s (hX (u j))) μ q ∈ J j →
          Moving (change s (hY (u j))) (Z (u j)) (I j) (F j) (Arrivals.error δ j)
            (label (change s (hX (u j))) μ q) μ q :=
  h.select

example {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
    {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
    (h : Universal.Family s hX hY Z U) (hf : ∀ j, Request (I j) (F j))
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (M : ℕ → ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) I F δ M ∧
      ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P →
      ∀ (m : ℕ) (v : Fin m → ℝ), (∀ i, v i = 0 ∨ 1 ≤ v i) →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∀ i : Fin m,
      (v i = 0 ∧ Mosaic.Tail (Z (u (n+i))) (Y (u (n+i))) (fun _ => x) ∧
        Records.Returns (change s (hY (u (n+i)))) x) ∨
      (1 ≤ v i ∧ x ∈ U (u (n+i)) ∧ |Island.parameter (Y (u (n+i))) x - v i| < ε) :=
  h.both hf hδ M

end LongArticle

section ReturnsAndGeodesics
open Set Filter Topology MeasureTheory Tidal Real Tidal.Geometry Tidal.Turn

open Tidal.Returns in
example :
    ∃ α ∈ Ioo (3/8:ℝ) (1/2),
      IsLeast (Set.range fun t : Set.Ioi (0:ℝ) =>
        (∫ x in (0:ℝ)..(t:ℝ), cos x^2)/(t:ℝ)) α ∧
      (∀ {s o κ c θ A B}, Initial s o κ c θ → A ≤ B →
        let f := state s κ θ
        f A 1 = 0 →
        α*total f A B ≤ kinetic f A B ∧ amplitudeSq (f A) ≤ bound f α A B) ∧
      ∀ {β δ κ P K b}, α < β → 0 < δ → exp κ*P = 2*π → 0 < K → Regularity.Start P b →
        ∀ A c θ, ∃ (s : Model) (o : Orbit) (B : ℝ),
          s.A = A ∧ s.K = K ∧ s.b = b ∧ s.P = P ∧ Initial s o κ c θ ∧ B ∈ Ioo A (A+δ) ∧
          let f := state s κ θ
          f A 1 = 0 ∧ kinetic f A B < β*total f A B ∧ bound f β A B < amplitudeSq (f A) :=
  Returns.optimal_fraction

open Tidal.Periods Tidal.Transport
variable {s : Model} {r : Replica.Reference}

example (h : Radial s r) (μ : Pilot.Plane) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    MeasurePreserving (Impulses.impulse s μ) volume (ENNReal.ofReal s.P • volume) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  exact Impulses.cylinder_law h μ

-- These two assertions also apply at infinite optical length.
example (h : Radial s r) : IsClosedEmbedding (AtRest.restore s r) :=
  AtRest.torus h

example (h : Radial s r) (w : Phase s.P) :
    w ∈ Set.range (AtRest.restore s r) ↔
      w.1.1 = 0 ∧ Impulses.impulse s w.1.1 w.1.2 = 0 :=
  AtRest.characterize h w

example (h : Radial s r) (hf : finiteTravel s) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    (∃ e : Phase s.P ≃ₜ Phase s.P, (e : Phase s.P → Phase s.P) = fullMap s.P (finish s) ∧
      MeasurePreserving e volume volume ∧
      TendstoLocallyUniformly (fun T => fullMap s.P (flow s T)) e atTop ∧
      TendstoLocallyUniformly (fun T => fullMap s.P (inverse s T)) e.symm atTop) ∧
    ∀ μ, ∃ f : Cylinder s.P ≃ₜ Cylinder s.P,
      (f : Cylinder s.P → Cylinder s.P) = reduced s.P (endPlane s μ) ∧
      MeasurePreserving f volume volume ∧
      TendstoLocallyUniformly (fun T => reduced s.P (evolve s μ T)) f atTop ∧
      TendstoLocallyUniformly (fun T => reduced s.P (slice (inverse s T) μ)) f.symm atTop :=
  Periods.geodesic_data h hf

end ReturnsAndGeodesics

section MovingFrame
open Set Filter Topology Tidal Real Tidal.Geometry Tidal.Tetrad Tidal.Letter
variable {s : Model} {r : Replica.Reference} {μ q : Pilot.Plane}
  {l d A y C D : ℝ} {b : Letter.Logbook A C y}
  (f : Generic.Excerpt r.o (Tetrad.angle s r μ q) (Tetrad.velocity s r μ q) d b)
  (h : Transport.Radial s r) (hw : Optical.Travel r.o l)

include f h in
example (B : ℝ) :
    ∀ᶠ i in atTop, ∀ e, Attached s μ q (announcement r d b i) e →
      ∀ N, Optics.weight (reading s μ q (announcement r d b i) e-N) ≤ B →
      Appointment s μ q (announcement r d b i) (era r d b i) (Letter.wait N) :=
  Tetrad.noisy_trigger f h B

include f h hw in
example (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ N, sufficient (reading s μ q T e) N (era r d b i) (K*log (era r d b i)) →
    ∀ R : Readout.Reading, R.From N →
      Reading s r μ q b d i T D (R.decode.phase+1) R.decode.duration R.fast ∧
      Resolved (reading s μ q T e) N R (exp (-(D*log (era r d b i)))) :=
  Tetrad.noisy_shape f h hw hD

end MovingFrame

section AgreementAndMeasurement
open Set Filter Topology MeasureTheory Tidal Real

open BianchiIX Tidal.Deviation Tidal.Calibration Tidal.Letter Tidal.Tube
open Tidal.Mixing (I)
example {W : ℕ → ℕ → ℝ} (hw : ∀ k i, W k i ∈ I) :
    ∀ᵐ p ∂area, ∀ i j k, Laws (W k) (moves i j p) ∧ Laws (W k) (moves j i p.swap) :=
  Tube.accidental hw

open Tidal.Tides Tidal.Spectral Tidal.Optics Tidal.Precision Tidal.Critical
open Tidal.Cost Tidal.Tangent
open scoped Matrix.Norms.Frobenius
example {M : Mat} (p : Tide M) (he : special M ∉ Complex.ofReal '' Icc (0:ℝ) 1) :
    ∃ V t, Ray M V t ∧ 0 < Tangent.coefficient M V t ∧
      ∀ (D : ℝ → Guard.Reports) (P : ℝ → Mat), Worst D M P →
        Tendsto (fun s => s^degree V*(‖special (P s)-special M‖/‖special M‖))
          (𝓝[>] 0) (𝓝 (Tangent.coefficient M V t)) :=
  Tangent.classification p he

end AgreementAndMeasurement

section LocalPrescription
open Set Filter Topology MeasureTheory Tidal
open Tidal.Bounds Tidal.Strip Tidal.Jets Tidal.Singular Tidal.Realize
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m : ℕ} {δ G : ℝ}
variable {d : α → Vector m}

example (h : Input s A d δ G) (b : α → ℝ) (k : ℕ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) k w q N B ∧
      RegularOn (A i) (s.size (-K) i) w :=
  Realize.smooth_prescription h b k j

example (h : Input s A d δ G) (b : α → ℝ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) 0 w q N B ∧
      RegularOn (A i) (s.size (-K) i) w ∧
      ∀ x, |x| ≤ s.size (-K) i → ∀ f : Option Field, ∀ n : ℕ,
        |iteratedDeriv n (measured w (A i) f) x| ≤ n.factorial * s.size K i ^ (n+1) :=
  Realize.analytic_prescription h b j

end LocalPrescription

section BackwardEvolution
open Set Filter Topology MeasureTheory Tidal Tidal.Disk
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι] [DecidableEq ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {ε : ℝ → ℝ} {e : X}
  {A : ℝ → X → (ι → ℂ) → ι → ℂ}
  {B : ℝ → X → (ι → ℂ) → (ι → ℂ) →L[ℂ] (ι → ℂ)}

example [FiniteDimensional ℂ X] (I : Segment S)
    (he : ‖e‖ ≤ 1) (h : Diagonal S L) (ha : Hol S A) (hb : Hol S B)
    (hn : ∀ t ∈ S, 0 ≤ ε t) (hi : IntegrableOn ε S)
    (hm : 512 * ((Fintype.card ι : ℝ) + 1) * (∫ s in S, ε s) ≤ 1)
    (hA : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 → ∀ i, ‖A t x v i‖ ≤ ε t)
    (hB : ∀ t ∈ S, ∀ x, ‖x‖ < 1 → ∀ v, ‖v‖ < 1 → ∀ i j,
      ‖B t x v (Pi.single j 1) i‖ ≤ ε t) :
    ∃ u, Terminal S (fun s => (Fintype.card ι + 1 : ℝ) * ε s) e L A B u ∧
      ∀ t ∈ S, ∀ x, ‖x‖ < 1/2 → ‖u t x‖ ≤
        4 * (Fintype.card ι + 1 : ℝ) * remaining S ε t :=
  Disk.backward_entries I he h ha hb hn hi hm hA hB

end BackwardEvolution

section ClockComparison
open Set Filter Topology Tidal Tidal.FreeFall Tidal.Geometry Tidal.Quadrature
open Tidal.ClockLimit

variable {s : Model} {X Y Z : ℕ → World} {U : ℕ → Set ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}

example (h : Universal.Family s hX hY Z U)
    (h₀ : (∃ o κ c θ, Returns.Initial s o κ c θ) ∨ Homogeneous.Uniform s.P s.g) :
    Stable s hY ∧ ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b : Regularity.Launch, b.2 0 ∈ Icc 0 s.P →
      ∀ d : Bool, ClockLimit.Close s (change s (hY n)) d b ε := by
  apply observation _ hY h.approximation.convergence
  rcases h₀ with ⟨_,_,_,_,h⟩|h
  · exact ClockLimit.radial h
  exact ClockLimit.homogeneous h

example (h : Stable s hY) (K : Set Regularity.Launch) (hK : IsCompact K)
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : Bool, ∀ b ∈ K, ClockLimit.Close s (change s (hY n)) d b ε ∧
      ∀ t ∈ Icc s.A B, ∃ w ≥ s.A,
        ClockLimit.elapsed (change s (hY n)) d b w = ClockLimit.elapsed s d b t ∧ |w-t| < ε ∧
        dist (signal (change s (hY n)) d b w) (signal s d b t) < ε := h K hK B ε hε

end ClockComparison

section HomogeneousMetric
open Set Tidal Tidal.Geometry Tidal.Homogeneous Tidal.KasnerChart
open scoped ContDiff

example {s : Model} (h : Branch s.P s.g) :
    ∃ α β, Roots s.g α β ∧ 1 < parameter s.g β ∧ parameter s.g β = √(α/β) ∧
    ContDiff ℝ ∞ (chart s α β) ∧
    ContDiffOn ℝ ∞ (unchart h α β) (Ioi 0 ×ˢ univ) ∧
    Set.BijOn (chart s α β) univ (Ioi 0 ×ˢ univ) ∧
    Set.InvOn (chart s α β) (unchart h α β) (Ioi 0 ×ˢ univ) univ ∧
    (∀ t x, Replica.left s x t = remain s t ∧ remain s t * s.theta (t,x) = 1) ∧
    (∀ p : Space, ∀ v w, s.metric (p.1,p.2 2) v w =
      kasner s α β (chart s α β p).1 (fderiv ℝ (chart s α β) p (direction v))
        (fderiv ℝ (chart s α β) p (direction w))) ∧
    (∀ z a b, straighten s α β (z+![a,b,s.P]) =
      straighten s α β z+straighten s α β ![a,b,s.P]) :=
  KasnerChart.complete h

end HomogeneousMetric

section MarkedOrientation
open Tidal Tidal.Geometry Tidal.Frame Tidal.Hodge
variable (s : Model) (p : Weaver.Point) (a b : ℝ)

example (i j : Axis) :
    Frame.sign j * covariant s p a b i j + Frame.sign i * covariant s p a b j i = 0 :=
  Hodge.killing s p a b i j

example :
    contract (fun k => contract (fun l =>
      (contract fun i => contract fun j =>
        volumeForm i j k l * field s p 1 0 i * field s p 0 1 j) *
        (Frame.sign l * covariant s p a b l k))) = s.K*b :=
  (Hodge.oriented s p a b).1

example :
    Hodge.product (weyl s p) (weyl s p) = 8*(s.scalar p).re ∧
    Hodge.product (weyl s p) (dual (weyl s p)) = 8*(s.scalar p).im :=
  Hodge.quadratic s p

end MarkedOrientation

section TerminalMomentum
open Set Filter Topology Tidal Real Tidal.Geometry Tidal.ImpulseLimit
open Tidal.Transport Tidal.Scattering
variable {s : Model} {r : Replica.Reference} {T : ℝ} {g : FinalGauge r.o r.offset}

example (h : Radial s r) (hT : s.A ≤ T) (μ q : Pilot.Plane) :
    s.K * |Transport.error s r g μ q T| ≤
      √(1 + 4*(μ 0)^2)*(exp (-T)*r.o.h (r.time T)) :=
  h.estimate g hT μ q

example (h : Radial s r) (hT : s.A ≤ T) (μ q : Pilot.Plane) :
    let v := r.time T
    let θ := r.angle (FreeFall.track s μ q T)
    |s.K*(Transport.kinetic s μ q T-Transport.residual s μ q) -
      2*r.o.n v*(μ 1-r.c*μ 0) + μ 0*(4*r.o.n v^2+r.o.φ v)/exp r.κ| ≤
      √(1+4*(μ 0)^2)*(exp (-T)*r.o.h v) +
      |μ 0| *|cos θ| *r.o.n v*√(4*r.o.n v^2+2*r.o.φ v)/exp r.κ :=
  ImpulseLimit.current h hT μ q

example : TendstoLocallyUniformlyOn sample value atTop {z | active z} :=
  ImpulseLimit.approximation

example : ContinuousOn endValue {y | admissible y} := ImpulseLimit.stability

example {R ω c θ K : ℝ} {v : Flux.Screen} {b : Marked.Base}
    (hs : Tidal.Radial.Realizes R ω v c θ K b s) (hR : 0 < R) (hω : 0 < ω)
    (hn : 0 < v 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0) (μ q : Pilot.Plane) :
    let y : Report := ((R,ω,v),K,![μ 0,μ 1-c*μ 0],
      ![θ+ω*q 0,q 1-Transport.shift s μ (q 0)])
    admissible y ∧ Transport.residual s μ q = endValue y :=
  ImpulseLimit.physical hs hR hω hn ha μ q

end TerminalMomentum

#print axioms Tidal.Turn.one_turn
#print axioms Tidal.Cuts.classify_pulse
#print axioms Tidal.diagonal_matrix
#print axioms Tidal.product_matrix
#print axioms Tidal.paired_blocks
#print axioms Tidal.paired_cylinders
#print axioms Tidal.Fiber.exists_base
#print axioms Tidal.Turn.Orbit.virial
#print axioms Tidal.Turn.Orbit.returns
#print axioms Tidal.Turn.State.start
#print axioms Tidal.Turn.State.chart_unique
#print axioms Tidal.Shadow.Train.Late.shadow
#print axioms Tidal.Shadow.Train.Late.clock
#print axioms Tidal.Shadow.Regular.irrational
#print axioms Tidal.Shadow.Regular.era
#print axioms Tidal.Shadow.compare
#print axioms Tidal.Transverse.growth
#print axioms Tidal.Transverse.matched
#print axioms Tidal.Transverse.defect_fit
#print axioms Tidal.Transverse.transverse
#print axioms Tidal.Transverse.bilip
#print axioms Tidal.Transverse.fibers
#print axioms Tidal.Transverse.typical
#print axioms Tidal.Flux.divergence
#print axioms Tidal.Flux.jacobian
#print axioms Tidal.Flux.preserves
#print axioms Tidal.Flux.flux
#print axioms Tidal.Flux.section_null
#print axioms Tidal.Flux.slice
#print axioms Tidal.Flux.low_rare
#print axioms Tidal.Flux.normal_envelope
#print axioms Tidal.Flux.slow_rare
#print axioms Tidal.Flux.hot_rare
#print axioms Tidal.Flux.near_rare
#print axioms Tidal.Flux.separated
#print axioms Tidal.Flux.tail_ae
#print axioms Tidal.Flux.zero_tail
#print axioms Tidal.Flux.rough_ae
#print axioms Tidal.Selection.measurable_angle
#print axioms Tidal.Selection.measurable_domain
#print axioms Tidal.Selection.transfer
#print axioms Tidal.Selection.families
#print axioms Tidal.Selection.Family.code
#print axioms Tidal.Selection.Family.bilip
#print axioms Tidal.Selection.Family.typical
#print axioms Tidal.Flux.deep_ae
#print axioms Tidal.Flux.dreading
#print axioms Tidal.Flux.contrast_tanh
#print axioms Tidal.Entropy.mean
#print axioms Tidal.Entropy.typical_ae
#print axioms Tidal.Entropy.Point.information
#print axioms Tidal.Entropy.Typical.lyapunov
#print axioms Tidal.Entropy.Point.surprise
#print axioms Tidal.Entropy.shannon
#print axioms Tidal.Entropy.information_rate
#print axioms Tidal.Deviation.on_cylinder
#print axioms Tidal.Deviation.Known.conditional
#print axioms Tidal.Deviation.Test.exponential
#print axioms Tidal.Deviation.Test.all_matchings
#print axioms Tidal.Deviation.exponential_bits
#print axioms Tidal.Deviation.matched_bits
#print axioms Tidal.Deviation.Label.frequencies
#print axioms Tidal.Deviation.matched_records
#print axioms Tidal.Crossover.tracks
#print axioms Tidal.Crossover.joint
#print axioms Tidal.Crossover.Track.orders
#print axioms Tidal.Crossover.Track.lifetime
#print axioms Tidal.Crossover.Track.uniform
#print axioms Tidal.Crossover.Track.running
#print axioms Tidal.Crossover.Track.window
#print axioms Tidal.Crossover.Track.prediction
#print axioms Tidal.Crossover.Track.decimal
#print axioms Tidal.Watch.cost_exp
#print axioms Tidal.Watch.moving_ae
#print axioms Tidal.Watch.cover
#print axioms Tidal.Watch.Regular.asymptotic
#print axioms Tidal.Watch.Regular.increment
#print axioms Tidal.Watch.Regular.limit
#print axioms Tidal.Watch.cylinder_step
#print axioms Tidal.Watch.locked
#print axioms Tidal.Watch.Horizon.inside
#print axioms Tidal.Watch.Horizon.certify
#print axioms Tidal.Watch.Horizon.regular
#print axioms Tidal.Watch.Horizon.Rate.covers
#print axioms Tidal.Watch.Horizon.Rate.limit
#print axioms Tidal.Watch.paired
#print axioms Tidal.Watch.Shared.first_time
#print axioms Tidal.Watch.Shared.at_first
#print axioms Tidal.Watch.bit_read
#print axioms Tidal.Watch.digit_read
#print axioms Tidal.Watch.Typical.prediction
#print axioms Tidal.Watch.Typical.decimals
#print axioms Tidal.Watch.Typical.full
#print axioms Tidal.Trim.probability_hit
#print axioms Tidal.Trim.conditional_hit
#print axioms Tidal.Trim.variance
#print axioms Tidal.Trim.trimmed
#print axioms Tidal.Trim.smaller_zero
#print axioms Tidal.Trim.least_law
#print axioms Tidal.Trim.unlimited
#print axioms Tidal.Trim.law
#print axioms Tidal.Trim.Law.minimum
#print axioms Tidal.Trim.Law.ratios
#print axioms Tidal.Trim.Law.one_era
#print axioms Tidal.Trim.individual
#print axioms Tidal.Trim.Individual.raw_law
#print axioms Tidal.Trim.Individual.partial
#print axioms Tidal.Trim.Individual.dominant
#print axioms Tidal.Ranks.resolved
#print axioms Tidal.Ranks.Along.limit
#print axioms Tidal.Ranks.uniform
#print axioms Tidal.Ranks.singular
#print axioms Tidal.Ranks.Along.blocks_limit
#print axioms Tidal.Ranks.Resolved.area_limit
#print axioms Tidal.Ranks.Resolved.diag_limit
#print axioms Tidal.Ranks.tails_law
#print axioms Tidal.Ranks.ones_probability
#print axioms Tidal.Ranks.deficit
#print axioms Tidal.Ranks.marked_probability
#print axioms Tidal.Ranks.decode_error
#print axioms Tidal.Ranks.bit_test
#print axioms Tidal.Ranks.recovered
#print axioms Tidal.Ranks.follows
#print axioms Tidal.Ranks.one_third
#print axioms Tidal.Ranks.two_thirds
#print axioms Tidal.Ranks.bands
#print axioms Tidal.Ranks.contains_iff
#print axioms Tidal.Ranks.extreme
#print axioms Tidal.Ranks.marked_eras
#print axioms Tidal.Timing.chain
#print axioms Tidal.Timing.Chain.event
#print axioms Tidal.Timing.Chain.members
#print axioms Tidal.Timing.Chain.energy_time
#print axioms Tidal.Timing.Chain.close
#print axioms Tidal.Timing.Chain.clock
#print axioms Tidal.Timing.proportion
#print axioms Tidal.Timing.cutoff
#print axioms Tidal.Timing.Stream.counts
#print axioms Tidal.Timing.Stream.compared
#print axioms Tidal.Timing.Stream.crossover
#print axioms Tidal.Timing.Stream.same_solution
#print axioms Tidal.Frame.koszul
#print axioms Tidal.Frame.residual
#print axioms Tidal.Frame.Equations.vacuum
#print axioms Tidal.Frame.Constraints.normal
#print axioms Tidal.Frame.Equations.weyl
#print axioms Tidal.Frame.Constraints.trace
#print axioms Tidal.Frame.Polar.vacuum
#print axioms Tidal.Frame.orthonormal
#print axioms Tidal.Frame.coordinate_connection
#print axioms Tidal.Frame.coordinate_vacuum
#print axioms Tidal.Frame.coordinate_weyl
#print axioms Tidal.Frame.Equations.balance
#print axioms Tidal.Data.slope_smooth
#print axioms Tidal.Data.product
#print axioms Tidal.Data.matrix
#print axioms Tidal.Data.constraints
#print axioms Tidal.Data.smooth
#print axioms Tidal.Data.fixed_twist
#print axioms Tidal.Data.varying
#print axioms Tidal.Data.amplitude
#print axioms Tidal.Data.matches_plateau
#print axioms Tidal.Data.angle_speed
#print axioms Tidal.Data.CausalOn.bound
#print axioms Tidal.Data.Arcs.length
#print axioms Tidal.Data.cone_subset
#print axioms Tidal.Data.setups
#print axioms Tidal.Data.Setup.left
#print axioms Tidal.Data.Setup.right
#print axioms Tidal.Data.Setup.initial_data
#print axioms Tidal.Domain.zero
#print axioms Tidal.Domain.uniqueness
#print axioms Tidal.Domain.radial_track
#print axioms Tidal.Domain.compatible
#print axioms Tidal.Domain.solve
#print axioms Tidal.Domain.agreement
#print axioms Tidal.Domain.left
#print axioms Tidal.Domain.right
#print axioms Tidal.Domain.covers
#print axioms Tidal.Domain.in_frame
#print axioms Tidal.Domain.disjoint_cones
#print axioms Tidal.Domain.isolated
#print axioms Tidal.Particle.Sky.force_le
#print axioms Tidal.Particle.flow_inj
#print axioms Tidal.Particle.sheet_inj
#print axioms Tidal.Particle.flies
#print axioms Tidal.Particle.pressure
#print axioms Tidal.Particle.Flight.geodesic
#print axioms Tidal.Particle.Geodesic.kill₁
#print axioms Tidal.Particle.Geodesic.kill₂
#print axioms Tidal.Particle.Geodesic.unique
#print axioms Tidal.Particle.all_directions
#print axioms Tidal.Particle.Geodesic.lift
#print axioms Tidal.Particle.Geodesic.metric
#print axioms Tidal.Liouville.preserves
#print axioms Tidal.Liouville.dominated
#print axioms Tidal.Liouville.lightspeed
#print axioms Tidal.Duration.finishes
#print axioms Tidal.Duration.uniform
#print axioms Tidal.Duration.clock_range
#print axioms Tidal.Duration.Schedule.watch_close
#print axioms Tidal.Duration.Schedule.limit
#print axioms Tidal.Uniqueness.momentum_lower
#print axioms Tidal.Uniqueness.injective
#print axioms Tidal.Uniqueness.canonical
#print axioms Tidal.Uniqueness.unique_limit
#print axioms Tidal.Uniqueness.torus
#print axioms Tidal.Residue.uniform
#print axioms Tidal.Pencil.factor
#print axioms Tidal.Pencil.Circle.orientation
#print axioms Tidal.Pencil.Circle.signfactor
#print axioms Tidal.Pencil.Shape.end_era
#print axioms Tidal.Tides.pencil_eq
#print axioms Tidal.Tides.physical_index
#print axioms Tidal.Tides.Far.speciality
#print axioms Tidal.Tides.dS
#print axioms Tidal.Tides.Sample.classify
#print axioms Tidal.Tides.reversal
#print axioms Tidal.Pulse.carry_bound
#print axioms Tidal.Pulse.verified
#print axioms Tidal.Pulse.Through.passage_once
#print axioms Tidal.Pulse.Through.end_once
#print axioms Tidal.Pulse.Through.transverse
#print axioms Tidal.Pulse.Record.all_pass
#print axioms Tidal.Pulse.Record.all_bits
#print axioms Tidal.Pulse.Record.lengths
#print axioms Tidal.Pulse.Prepared.observe
#print axioms Tidal.Pulse.prepared
#print axioms Tidal.Pulse.Record.follows
#print axioms Tidal.Pulse.Record.forecast
#print axioms Tidal.Pulse.exponential
#print axioms Tidal.Pulse.locate
#print axioms Tidal.Pulse.focus
#print axioms Tidal.Pulse.calibration
#print axioms Tidal.Spectral.spectrum
#print axioms Tidal.Spectral.continuous_radius
#print axioms Tidal.Cutoff.Track.stop_spec
#print axioms Tidal.Cutoff.Track.positives
#print axioms Tidal.Cutoff.Track.negatives
#print axioms Tidal.Cutoff.Track.proper_count
#print axioms Tidal.Cutoff.Track.close
#print axioms Tidal.Cutoff.two
#print axioms Tidal.Letter.design
#print axioms Tidal.Letter.positive_bases
#print axioms Tidal.Letter.Design.simultaneous
#print axioms Tidal.Letter.Logbook.digits
#print axioms Tidal.Letter.Logbook.future
#print axioms Tidal.Letter.PairData.windows
#print axioms Tidal.Letter.PairData.original
#print axioms Tidal.Letter.PairData.law
#print axioms Tidal.Letter.Logbook.nat
#print axioms Tidal.Letter.PairData.ranks
#print axioms Tidal.Letter.PairData.excursions
#print axioms Tidal.Letter.PairData.memory
#print axioms Tidal.Letter.PairData.band
#print axioms Tidal.Letter.Law.uniform
#print axioms Tidal.Letter.Law.orders
#print axioms Tidal.Letter.Law.earliest
#print axioms Tidal.Letter.Law.lifetime
#print axioms Tidal.Letter.Law.decimal
#print axioms Tidal.Letter.Law.prediction
#print axioms Tidal.Letter.Law.clocks
#print axioms Tidal.Letter.Law.crossover
#print axioms Tidal.Letter.Law.counts
#print axioms Tidal.Letter.frozen
#print axioms Tidal.Domain.invertible
#print axioms Tidal.Domain.follows
#print axioms Tidal.Domain.local_copy
#print axioms Tidal.Letter.experiments
#print axioms Tidal.Letter.Experiment.left
#print axioms Tidal.Letter.Experiment.right
#print axioms Tidal.Letter.Experiment.observe
#print axioms Tidal.Letter.Experiment.Printed.remote
#print axioms Tidal.Letter.Experiment.Printed.split
#print axioms Tidal.Spectral.lift_split
#print axioms Tidal.Spectral.curves
#print axioms Tidal.Spectral.distinct
#print axioms Tidal.Spectral.singled
#print axioms Tidal.Spectral.eigenvalues
#print axioms Tidal.Boost.orthonormal
#print axioms Tidal.Boost.transform
#print axioms Tidal.Boost.orthogonal
#print axioms Tidal.Boost.measured
#print axioms Tidal.Boost.index
#print axioms Tidal.Spectral.pairing
#print axioms Tidal.Spectral.by_coefficients
#print axioms Tidal.Optics.projects
#print axioms Tidal.Optics.trace_power
#print axioms Tidal.Optics.Star.read
#print axioms Tidal.Optics.Fast.matrix
#print axioms Tidal.Optics.equal_power
#print axioms Tidal.Optics.ordered
#print axioms Tidal.Optics.magnitude
#print axioms Tidal.Optics.branch
#print axioms Tidal.Instant.local_scale
#print axioms Tidal.Instant.begin_late
#print axioms Tidal.Instant.Layer.energy
#print axioms Tidal.Instant.Layer.speed
#print axioms Tidal.Instant.Layer.density
#print axioms Tidal.Instant.Traveller.packet_equal
#print axioms Tidal.Instant.Traveller.boost
#print axioms Tidal.Instant.identity
#print axioms Tidal.Instant.Traveller.tail_bound
#print axioms Tidal.Instant.time_left
#print axioms Tidal.Instant.interval
#print axioms Tidal.Instant.universal
#print axioms Tidal.Instant.Visit.predict
#print axioms Tidal.Instant.Series.estimate
#print axioms Tidal.Instant.moving_ae
#print axioms Tidal.Letter.Logbook.predict
#print axioms Tidal.Letter.Logbook.asymptotic
#print axioms Tidal.Letter.predicts_ae
#print axioms Tidal.Letter.Experiment.instruments
#print axioms Tidal.Rigidity.propagate
#print axioms Tidal.Rigidity.scalar_eq
#print axioms Tidal.Rigidity.at_zero
#print axioms Tidal.Rigidity.inhomogeneous
#print axioms Tidal.Rigidity.observed
#print axioms Tidal.Rigidity.rank_in
#print axioms Tidal.Poles.geodesic
#print axioms Tidal.Poles.quiet
#print axioms Tidal.Poles.changes
#print axioms Tidal.Poles.estimate
#print axioms Tidal.Poles.uniform
#print axioms Tidal.Poles.diverges
#print axioms Tidal.Spectral.Sorted.criterion
#print axioms Tidal.Spectral.Sorted.results
#print axioms Tidal.Spectral.negative_range
#print axioms Tidal.Spectral.recovery
#print axioms Tidal.Pulse.ratio_accuracy
#print axioms Tidal.Taub.shifted
#print axioms Tidal.Taub.peak
#print axioms Tidal.Taub.Profile.ricci
#print axioms Tidal.Taub.Profile.bracket_eq
#print axioms Tidal.Taub.Profile.connection
#print axioms Tidal.Taub.Profile.expansion
#print axioms Tidal.Taub.Profile.diagonal
#print axioms Tidal.Taub.Transition.passage_unique
#print axioms Tidal.Taub.Transition.era_unique
#print axioms Tidal.Taub.Transition.height_bound
#print axioms Tidal.Taub.Transition.values
#print axioms Tidal.Taub.Transition.order
#print axioms Tidal.Taub.Transition.covers
#print axioms Tidal.Taub.Transition.transverse
#print axioms Tidal.Taub.ends
#print axioms Tidal.Taub.end_tides
#print axioms Tidal.Taub.kasner
#print axioms Tidal.Zoom.expression
#print axioms Tidal.Zoom.derivatives
#print axioms Tidal.Zoom.Chart.solution
#print axioms Tidal.Zoom.Chart.coordinates
#print axioms Tidal.Zoom.Chart.jacobian
#print axioms Tidal.Zoom.Chart.pullback
#print axioms Tidal.Zoom.estimate
#print axioms Tidal.Zoom.box
#print axioms Tidal.Zoom.increasing
#print axioms Tidal.Zoom.window_accuracy
#print axioms Tidal.Zoom.smooth_window
#print axioms Tidal.Zoom.Passage.unique
#print axioms Tidal.Zoom.Passage.taub
#print axioms Tidal.Zoom.taub_passage
#print axioms Tidal.Zoom.Side.scales
#print axioms Tidal.Zoom.Side.exponents
#print axioms Tidal.Zoom.Side.kasner_window
#print axioms Tidal.Zoom.Probe.shape
#print axioms Tidal.Zoom.bands
#print axioms Tidal.Zoom.TidalBand.measured
#print axioms Tidal.Pulse.Anchor.avoids
#print axioms Tidal.Pulse.rational
#print axioms Tidal.Pulse.distinguish
#print axioms Tidal.Letter.Logbook.row
#print axioms Tidal.Letter.Logbook.selected
#print axioms Tidal.Letter.Logbook.pick
#print axioms Tidal.Letter.Logbook.bracket
#print axioms Tidal.Letter.PairData.picked
#print axioms Tidal.Zoom.Chart.periods
#print axioms Tidal.Zoom.Rotation.flow
#print axioms Tidal.Zoom.Rotation.homogeneous
#print axioms Tidal.Zoom.Rotation.gram
#print axioms Tidal.Zoom.Rotation.inverse
#print axioms Tidal.Zoom.Rotation.derivative
#print axioms Tidal.Zoom.Rotation.pull
#print axioms Tidal.Zoom.Chart.normal
#print axioms Tidal.Zoom.reach
#print axioms Tidal.Zoom.Rotation.estimate
#print axioms Tidal.Zoom.exact_model
#print axioms Tidal.Zoom.comparison
#print axioms Tidal.Zoom.at_maximum
#print axioms Tidal.Zoom.at_end
#print axioms Tidal.Generic.change_density
#print axioms Tidal.Generic.recurrent
#print axioms Tidal.Generic.checkpoint
#print axioms Tidal.Generic.Checkpoint.any_direction
#print axioms Tidal.Generic.radial
#print axioms Tidal.Generic.Survey.off_poles
#print axioms Tidal.Generic.Survey.simultaneous
#print axioms Tidal.Generic.Survey.finite
#print axioms Tidal.Generic.Survey.free_fall
#print axioms Tidal.Generic.Excerpt.pulse
#print axioms Tidal.Generic.Excerpt.marker
#print axioms Tidal.Generic.Excerpt.test
#print axioms Tidal.Generic.Excerpt.reading
#print axioms Tidal.Generic.Excerpt.transverse
#print axioms Tidal.Generic.Excerpt.clock
#print axioms Tidal.Generic.Excerpt.words
#print axioms Tidal.Generic.Excerpt.blocks
#print axioms Tidal.Generic.Excerpt.ranks
#print axioms Tidal.Generic.Excerpt.powers
#print axioms Tidal.Areal.equations
#print axioms Tidal.Areal.preserves
#print axioms Tidal.Areal.area_jacobian
#print axioms Tidal.Areal.cross_jacobian
#print axioms Tidal.Areal.density_flux
#print axioms Tidal.Areal.crossing_flux
#print axioms Tidal.Letter.per_digit
#print axioms Tidal.Letter.memory_decimal
#print axioms Tidal.Letter.selected_percentage
#print axioms Tidal.Weaver.admissible
#print axioms Tidal.Weaver.Development.diagonal
#print axioms Tidal.Weaver.areal
#print axioms Tidal.Vacuum.coordinate_vacuum
#print axioms Tidal.Vacuum.balance
#print axioms Tidal.Vacuum.Initial.length_derivative
#print axioms Tidal.Vacuum.Local.physical
#print axioms Tidal.Vacuum.fall
#print axioms Tidal.Vacuum.measures
#print axioms Tidal.Vacuum.worlds
#print axioms Tidal.Letter.families
#print axioms Tidal.Letter.Family.observers
#print axioms Tidal.Letter.Actual.regular
#print axioms Tidal.Letter.Actual.marker
#print axioms Tidal.Letter.Actual.pulse
#print axioms Tidal.Letter.Actual.transverse
#print axioms Tidal.Letter.Actual.test
#print axioms Tidal.Letter.Actual.scale
#print axioms Tidal.Finite.strict
#print axioms Tidal.Finite.stable
#print axioms Tidal.Finite.Nearby.returns
#print axioms Tidal.Finite.Nearby.peaks
#print axioms Tidal.Finite.perturb
#print axioms Tidal.Finite.Piece.count
#print axioms Tidal.Finite.local_right
#print axioms Tidal.Boost.regular
#print axioms Tidal.Finite.reproduce
#print axioms Tidal.Finite.evaluate
#print axioms Tidal.Letter.Family.prefixes
#print axioms Tidal.Sharp.phase_accuracy
#print axioms Tidal.Sharp.era_accuracy
#print axioms Tidal.Sharp.energy_clock
#print axioms Tidal.Sharp.diophantine
#print axioms Tidal.Sharp.separation
#print axioms Tidal.Sharp.coefficients
#print axioms Tidal.Sharp.approximate
#print axioms Tidal.Sharp.accuracy
#print axioms Tidal.Sharp.resolution
#print axioms Tidal.Taub.Transition.semicircle
#print axioms Tidal.Taub.Transition.orientation
#print axioms Tidal.Taub.Transition.axes
#print axioms Tidal.Taub.Transition.quotients
#print axioms Tidal.Taub.Transition.shapes
#print axioms Tidal.Taub.Transition.tides
#print axioms Tidal.Gauge.determinant
#print axioms Tidal.Gauge.hodge
#print axioms Tidal.Gauge.proper
#print axioms Tidal.Gauge.observer
#print axioms Tidal.Gauge.clocks
#print axioms Tidal.Letter.Actual.axes
#print axioms Tidal.Letter.Actual.cuts
#print axioms Tidal.Letter.Actual.read
#print axioms Tidal.Letter.Actual.oriented
#print axioms Tidal.Letter.Actual.precision
#print axioms Tidal.Letter.Actual.resolution
#print axioms Tidal.Principal.cayley
#print axioms Tidal.Principal.decomposition
#print axioms Tidal.Principal.fractions
#print axioms Tidal.Principal.principal
#print axioms Tidal.Letter.Actual.principal
#print axioms Tidal.Motion.Along.unique
#print axioms Tidal.Motion.unique
#print axioms Tidal.Letter.Actual.unique
#print axioms Tidal.Letter.Flight.Same.axes
#print axioms Tidal.Causal.barrier
#print axioms Tidal.Causal.speed
#print axioms Tidal.Causal.Ray.stays
#print axioms Tidal.Letter.Family.cones
#print axioms Tidal.Letter.Family.isolated
#print axioms Tidal.Causal.horizon_bound
#print axioms Tidal.Causal.Window.extent
#print axioms Tidal.Causal.Window.lift
#print axioms Tidal.Causal.Window.sharp
#print axioms Tidal.Letter.Family.reach_left
#print axioms Tidal.Letter.Family.reach_right
#print axioms Tidal.Boundary.excess
#print axioms Tidal.Boundary.fresh
#print axioms Tidal.Boundary.band
#print axioms Tidal.Letter.Law.layer
#print axioms Tidal.Letter.Law.edge
#print axioms Tidal.Letter.Law.critical
#print axioms Tidal.Letter.Law.window
#print axioms Tidal.Letter.Law.quarter
#print axioms Tidal.Letter.Law.dials
#print axioms Tidal.Letter.Logbook.undo
#print axioms Tidal.Letter.exponent_error
#print axioms Tidal.Letter.Law.runout
#print axioms Tidal.Boundary.slope
#print axioms Tidal.Letter.Logbook.inverse
#print axioms Tidal.Letter.Law.fresh_limit
#print axioms Tidal.Letter.Logbook.calendar
#print axioms Tidal.Letter.Logbook.finite_lifetime
#print axioms Tidal.Letter.Actual.encounters
#print axioms Tidal.Letter.Actual.finite
#print axioms Tidal.Letter.Actual.transversality
#print axioms Tidal.Letter.Actual.reached
#print axioms Tidal.Letter.Actual.exact_level
#print axioms Tidal.Letter.Actual.bit_count
#print axioms Tidal.Letter.Actual.passage_count
#print axioms Tidal.Letter.Actual.original_count
#print axioms Tidal.Letter.Actual.labels
#print axioms Tidal.Letter.Actual.calibration
#print axioms Tidal.Letter.Actual.forecast
#print axioms Tidal.Calibration.stable
#print axioms Tidal.Calibration.ideal
#print axioms Tidal.Calibration.distance
#print axioms Tidal.Calibration.conditioning
#print axioms Tidal.Calibration.slope
#print axioms Tidal.Calibration.rank_bound
#print axioms Tidal.Letter.Actual.precursor
#print axioms Tidal.Letter.synchronous
#print axioms Tidal.Letter.test_bound
#print axioms Tidal.Letter.Strip.law
#print axioms Tidal.Letter.Strip.limit
#print axioms Tidal.Letter.PairData.false_matches
#print axioms Tidal.Letter.PairData.vanishing
#print axioms Tidal.Letter.true_matches
#print axioms Tidal.Letter.contrast
#print axioms Tidal.Letter.both_orders
#print axioms Tidal.Letter.PairData.fair
#print axioms Tidal.Letter.PairData.uniform
#print axioms Tidal.Letter.PairData.marginal
#print axioms Tidal.Liouville.Joint.continuous
#print axioms Tidal.Liouville.continuous_path
#print axioms Tidal.Liouville.continuous_limit
#print axioms Tidal.Liouville.regular_ae
#print axioms Tidal.Liouville.fast_ae
#print axioms Tidal.Liouville.bijective
#print axioms Tidal.Liouville.Uniform.covers
#print axioms Tidal.Liouville.Uniform.preserves_area
#print axioms Tidal.Liouville.Uniform.inverse
#print axioms Tidal.Liouville.volume_preserving
#print axioms Tidal.Liouville.joint_inverse
#print axioms Tidal.Uniqueness.cyclic_le
#print axioms Tidal.Uniqueness.Terminal.torus
#print axioms Tidal.Generic.Survey.regular_flight
#print axioms Tidal.Generic.Survey.plane
#print axioms Tidal.Generic.Survey.phase_space
#print axioms Tidal.Scattering.translations
#print axioms Tidal.Scattering.lift
#print axioms Tidal.Scattering.reversible
#print axioms Tidal.Scattering.regular_slice
#print axioms Tidal.Scattering.momentum_limit
#print axioms Tidal.Scattering.FinalGauge.expansion
#print axioms Tidal.Scattering.FinalGauge.at_horizon
#print axioms Tidal.Scattering.FinalGauge.memory_bounds
#print axioms Tidal.Scattering.FinalGauge.kick
#print axioms Tidal.Scattering.first_order
#print axioms Tidal.gauss_tail_pair
#print axioms Tidal.Recurrence.union_bound
#print axioms Tidal.Recurrence.criterion
#print axioms Tidal.Recurrence.typical
#print axioms Tidal.Timing.Chain.precise
#print axioms Tidal.Letter.choices_for
#print axioms Tidal.Letter.families_for
#print axioms Tidal.Letter.synchronized
#print axioms Tidal.Letter.decimal_test
#print axioms Tidal.Letter.calibrated_test
#print axioms Tidal.Letter.PairData.threshold
#print axioms Tidal.Letter.PairData.schedule
#print axioms Tidal.Letter.PairData.critical
#print axioms Tidal.Letter.PairData.eventual_rejection
#print axioms Tidal.Letter.Actual.two_cuts
#print axioms Tidal.Letter.oblique_ae
#print axioms Tidal.Letter.PairData.independent_process
#print axioms Tidal.Letter.PairData.original_process
#print axioms Tidal.Letter.Law.statistics
#print axioms Tidal.Letter.Law.quantitative
#print axioms Tidal.Letter.Family.result
#print axioms Tidal.Letter.exists_full_tidal_statistics
#print axioms Tidal.Symmetry.spacelike
#print axioms Tidal.Symmetry.cell
#print axioms Tidal.Symmetry.killing
#print axioms Tidal.Symmetry.twist
#print axioms Tidal.Symmetry.normal_rate
#print axioms Tidal.Symmetry.area_rate
#print axioms Tidal.Symmetry.development
#print axioms Tidal.Symmetry.coframe_scale
#print axioms Tidal.Symmetry.relative
#print axioms Tidal.Symmetry.levi_civita
#print axioms Tidal.Symmetry.dilation
#print axioms Tidal.Symmetry.vacuum
#print axioms Tidal.Symmetry.magnitude
#print axioms Tidal.Symmetry.proper_scale
#print axioms Tidal.Symmetry.wedge_formula
#print axioms Tidal.Symmetry.matrix_eq
#print axioms Tidal.Symmetry.matrix_scale
#print axioms Tidal.Symmetry.dials
#print axioms Tidal.Symmetry.cutoff
#print axioms Tidal.Letter.Observed.generator
#print axioms Tidal.Letter.Observed.singular
#print axioms Tidal.Letter.Logbook.collapse
#print axioms Tidal.Letter.Axes.dials
#print axioms Tidal.Letter.Family.geometry
#print axioms Tidal.Letter.common_section
#print axioms Tidal.Letter.tidal_section_for
#print axioms Tidal.Letter.tidal_section
#print axioms Tidal.Intrinsic.bracket_eq
#print axioms Tidal.Intrinsic.sectional
#print axioms Tidal.Intrinsic.hamiltonian
#print axioms Tidal.Intrinsic.transverse
#print axioms Tidal.Intrinsic.codazzi
#print axioms Tidal.Letter.Family.wave
#print axioms Tidal.Letter.Family.entire
#print axioms Tidal.Letter.corrected
#print axioms Tidal.Letter.Family.spacetime_rank
#print axioms Tidal.Letter.Worldline.nearby
#print axioms Tidal.Letter.Family.shield
#print axioms Tidal.Letter.Family.identical
#print axioms Tidal.Letter.Family.constraints
#print axioms Tidal.Letter.Family.scalar_variation
#print axioms Tidal.Letter.Family.polar_path
#print axioms Tidal.Letter.Family.polar
#print axioms Tidal.Letter.Family.polar_varies
#print axioms Tidal.Letter.Family.polar_diverges
#print axioms Tidal.Mixing.contraction
#print axioms Tidal.Mixing.adjoint
#print axioms Tidal.Mixing.interval
#print axioms Tidal.Mixing.product
#print axioms Tidal.Mixing.Good.variance
#print axioms Tidal.Mixing.strong
#print axioms Tidal.Mixing.convergent
#print axioms Tidal.Tube.connected
#print axioms Tidal.Tube.sensitivity
#print axioms Tidal.Tube.avoided
#print axioms Tidal.Tube.agreement
#print axioms Tidal.Tube.reliable
#print axioms Tidal.Tube.Reliable.rate
#print axioms Tidal.Tube.derivative
#print axioms Tidal.Tube.level_deriv
#print axioms Tidal.Tube.slice_limit
#print axioms Tidal.Tube.volume_limit
#print axioms Tidal.Tube.coefficient_pos
#print axioms Tidal.Tube.coefficient_eq
#print axioms Tidal.Tube.coefficient_decimal
#print axioms Tidal.Tube.lower_bound
#print axioms Tidal.Tube.expected_limit
#print axioms Tidal.Tube.Reliable.shrinking
#print axioms Tidal.Tube.harmonic_ratio
#print axioms Tidal.Tube.Reliable.logarithmic
#print axioms Tidal.Letter.typical_counts
#print axioms Tidal.Letter.TypicalCounts.rates
#print axioms Tidal.Letter.tidal_census_for
#print axioms Tidal.Letter.tidal_census
#print axioms Tidal.Tube.unpack
#print axioms Tidal.Tube.controlled
#print axioms Tidal.Tube.early_follows
#print axioms Tidal.Tube.no_atoms
#print axioms Tidal.Tube.distribution_lipschitz
#print axioms Tidal.Tube.fixed
#print axioms Tidal.Tube.after_deletions
#print axioms Tidal.Tube.uniform
#print axioms Tidal.Pulse.View.signals
#print axioms Tidal.Pulse.markers
#print axioms Tidal.Letter.Ready.warnings
#print axioms Tidal.Letter.Actual.notice_all
#print axioms Tidal.Letter.Actual.earlier_bit
#print axioms Tidal.Letter.Actual.earlier_digits
#print axioms Tidal.Letter.Actual.anticipate
#print axioms Tidal.Letter.Family.Report.warnings
#print axioms Tidal.Letter.tidal_advance_for
#print axioms Tidal.Letter.tidal_advance
#print axioms Tidal.Tube.products
#print axioms Tidal.Tube.fractional
#print axioms Tidal.Tube.phaseP_error
#print axioms Tidal.Tube.phaseE_error
#print axioms Tidal.Letter.Logbook.corrected
#print axioms Tidal.Letter.Logbook.decimal_forecast
#print axioms Tidal.Letter.Logbook.fine_forecast
#print axioms Tidal.Letter.Actual.reports
#print axioms Tidal.Tube.LogLaw.series
#print axioms Tidal.Tube.LogLaw.expansion
#print axioms Tidal.Tube.LogLaw.spacing
#print axioms Tidal.Tube.spacing_interval
#print axioms Tidal.Sheets.Sweep.chord
#print axioms Tidal.Sheets.Walk.crosses
#print axioms Tidal.Sheets.Trip.encounter
#print axioms Tidal.Sheets.Trip.measured
#print axioms Tidal.Sheets.Trip.no_era
#print axioms Tidal.Sheets.Trip.sequence
#print axioms Tidal.Sheets.spacelike
#print axioms Tidal.Sheets.transverse
#print axioms Tidal.Sheets.surface
#print axioms Tidal.Letter.Family.surfaces
#print axioms Tidal.Rest.margin
#print axioms Tidal.Rest.dceiling
#print axioms Tidal.Rest.Clock.limit
#print axioms Tidal.Rest.exceptional
#print axioms Tidal.Rest.quadrature
#print axioms Tidal.Rest.Fit.total_time
#print axioms Tidal.Optics.selectStar
#print axioms Tidal.Instant.Visit.calibrate
#print axioms Tidal.Rest.Slow.units
#print axioms Tidal.Rest.any_geodesic
#print axioms Tidal.Rest.geodesic
#print axioms Tidal.Rest.normal
#print axioms Tidal.Rest.Forecast.limit
#print axioms Tidal.Rest.Forecast.threshold
#print axioms Tidal.Rest.Forecast.launch
#print axioms Tidal.Rest.Forecast.twist
#print axioms Tidal.Rest.triad
#print axioms Tidal.Letter.Actual.single
#print axioms Tidal.Letter.Actual.both_clocks
#print axioms Tidal.Precision.Tide.simple
#print axioms Tidal.Precision.Tide.principal
#print axioms Tidal.Letter.Actual.tide
#print axioms Tidal.Letter.Actual.negative_principal
#print axioms Tidal.Precision.Tide.strict
#print axioms Tidal.Precision.Tide.nearest
#print axioms Tidal.Precision.formula
#print axioms Tidal.Precision.Tide.excursions
#print axioms Tidal.Precision.Tide.bounded
#print axioms Tidal.Precision.quadratic_error
#print axioms Tidal.Precision.cubic_error
#print axioms Tidal.Precision.fringe
#print axioms Tidal.Precision.Cost.threshold
#print axioms Tidal.Precision.Cost.boosted
#print axioms Tidal.Precision.Cost.exponent
#print axioms Tidal.Precision.Price.clock
#print axioms Tidal.Precision.Price.entropy
#print axioms Tidal.Precision.geodesic_resilient
#print axioms Tidal.Precision.scale
#print axioms Tidal.Letter.Actual.sensitivity
#print axioms Tidal.Letter.Actual.digits
#print axioms Tidal.Letter.Actual.stable
#print axioms Tidal.Guard.digit
#print axioms Tidal.Guard.beam
#print axioms Tidal.Guard.geodesic
#print axioms Tidal.Letter.Actual.guard_digit
#print axioms Tidal.Letter.Actual.metered
#print axioms Tidal.Letter.Actual.matrix_decimal
#print axioms Tidal.Letter.height_accuracy
#print axioms Tidal.Letter.Logbook.capacity
#print axioms Tidal.Letter.Logbook.ahead
#print axioms Tidal.Letter.Actual.matrix_ahead
#print axioms Tidal.Letter.Actual.ahead
#print axioms Tidal.Letter.Actual.exact_ahead
#print axioms Tidal.Taub.classify
#print axioms Tidal.Taub.range
#print axioms Tidal.Taub.clock
#print axioms Tidal.Taub.normalized_form
#print axioms Tidal.Taub.cosmic
#print axioms Tidal.Taub.physical
#print axioms Tidal.Taub.nonflat
#print axioms Tidal.Taub.degenerate
#print axioms Tidal.Torus.circles
#print axioms Tidal.Torus.charts
#print axioms Tidal.Torus.projection
#print axioms Tidal.Torus.act
#print axioms Tidal.Torus.free
#print axioms Tidal.Torus.fibers
#print axioms Tidal.Torus.tangent
#print axioms Tidal.Torus.pullback
#print axioms Tidal.Torus.isometry
#print axioms Tidal.Torus.spacelike
#print axioms Tidal.Torus.orbit
#print axioms Tidal.Torus.least
#print axioms Tidal.Torus.embedded
#print axioms Tidal.Torus.signal.reaches
#print axioms Tidal.Letter.Family.proper_arcs
#print axioms Tidal.Letter.Family.compact_cones
#print axioms Tidal.Letter.Family.compact_isolation
#print axioms Tidal.Dual.cosine
#print axioms Tidal.Dual.geodesic
#print axioms Tidal.Dual.once
#print axioms Tidal.Dual.speed
#print axioms Tidal.Dual.wave_iff
#print axioms Tidal.Dual.wave
#print axioms Tidal.Dual.origin
#print axioms Tidal.Dual.reconstruct
#print axioms Tidal.Dual.unique
#print axioms Tidal.Letter.Family.polarization
#print axioms Tidal.Letter.Family.exchange
#print axioms Tidal.Stability.contact
#print axioms Tidal.Stability.principle
#print axioms Tidal.Stability.estimate
#print axioms Tidal.Stability.unique
#print axioms Tidal.Stability.prolong
#print axioms Tidal.Stability.Family.orders
#print axioms Tidal.Stability.Family.derivatives
#print axioms Tidal.Stability.Family.observable
#print axioms Tidal.Stability.same_metric
#print axioms Tidal.Stability.same_curvature
#print axioms Tidal.Stability.metric
#print axioms Tidal.Stability.curvature
#print axioms Tidal.Letter.Family.finite_slabs
#print axioms Tidal.Areal.divergence
#print axioms Tidal.Section.slope_anti
#print axioms Tidal.Section.Late.lip
#print axioms Tidal.Section.Late.isometry
#print axioms Tidal.Section.Late.folded
#print axioms Tidal.Section.Late.fiber
#print axioms Tidal.Section.Late.distortion
#print axioms Tidal.Section.transverse
#print axioms Tidal.Section.typical
#print axioms Tidal.Data.control
#print axioms Tidal.Section.Majorant.prepare
#print axioms Tidal.Section.calibrate
#print axioms Tidal.Section.Calibrated.sweeps
#print axioms Tidal.Section.readout
#print axioms Tidal.Deviation.lower_cylinder
#print axioms Tidal.Deviation.two_tails
#print axioms Tidal.ergodic_pair
#print axioms Tidal.Deviation.Local.loss
#print axioms Tidal.Deviation.Trial.average
#print axioms Tidal.Deviation.Label.variation_limit
#print axioms Tidal.Deviation.Label.exponential
#print axioms Tidal.Deviation.exponential_records
#print axioms Tidal.Deviation.protected_ae
#print axioms Tidal.Letter.adaptive
#print axioms Tidal.Crossover.Base.scale
#print axioms Tidal.Crossover.Scale.bounds
#print axioms Tidal.Crossover.Schedule.slices
#print axioms Tidal.Crossover.hole_bound
#print axioms Tidal.Guard.projected
#print axioms Tidal.Guard.joint
#print axioms Tidal.Precision.cubic_residual
#print axioms Tidal.Guard.ratio
#print axioms Tidal.Guard.Fits.rest
#print axioms Tidal.Guard.diagonal_bound
#print axioms Tidal.Letter.Actual.readings
#print axioms Tidal.Letter.Family.Report.pairing
#print axioms Tidal.Letter.Family.Census.complete
#print axioms Tidal.Letter.exists_full_letter_for
#print axioms Tidal.Letter.exists_full_letter
#print axioms Tidal.Cost.logarithmic
#print axioms Tidal.Cost.resize
#print axioms Tidal.Cost.polynomial
#print axioms Tidal.Cost.price
#print axioms Tidal.Cost.max_width
#print axioms Tidal.Cost.lipschitz
#print axioms Tidal.Cost.absolute
#print axioms Tidal.Cost.Resolves.noise
#print axioms Tidal.Cost.Resolves.limit
#print axioms Tidal.Cost.both
#print axioms Tidal.Cost.Reads.robust
#print axioms Tidal.Letter.Actual.area_both
#print axioms Tidal.Sharp.endpoint
#print axioms Tidal.Sharp.uniform
#print axioms Tidal.Sharp.polynomial
#print axioms Tidal.Pulse.Window.retained
#print axioms Tidal.Pulse.View.brief
#print axioms Tidal.Letter.Snapshot.reserve
#print axioms Tidal.Letter.Snapshot.accepts
#print axioms Tidal.Letter.Snapshot.absolute
#print axioms Tidal.Letter.Logbook.automatic
#print axioms Tidal.Letter.Logbook.range
#print axioms Tidal.Letter.Actual.full_reading
#print axioms Tidal.Letter.Actual.snapshot
#print axioms Tidal.Letter.Actual.fixed_resolution
#print axioms Tidal.Cost.tangent
#print axioms Tidal.Cost.saturated_point
#print axioms Tidal.Cost.nearest
#print axioms Tidal.Section.include_domain
#print axioms Tidal.Letter.Logbook.Q_eq
#print axioms Tidal.Entropy.length
#print axioms Tidal.Entropy.Point.exact
#print axioms Tidal.Cutoff.overtake
#print axioms Tidal.Cutoff.swap
#print axioms Tidal.Sharp.joint_separation
#print axioms Tidal.Sharp.farey
#print axioms Tidal.Letter.Actual.farey
#print axioms Tidal.Watch.rollover
#print axioms Tidal.Watch.shorter
#print axioms Tidal.Watch.twos
#print axioms Tidal.Watch.proximity
#print axioms Tidal.Watch.deadlines
#print axioms Tidal.Watch.Typical.deficit
#print axioms Tidal.Letter.Logbook.horizons
#print axioms Tidal.Watch.finite
#print axioms Tidal.Letter.Logbook.gauge_increasing
#print axioms Tidal.Letter.Tilt.spread_eq
#print axioms Tidal.Letter.Tilt.exact_ratio
#print axioms Tidal.Letter.Tilt.plateau
#print axioms Tidal.Letter.Tilt.read_coeff
#print axioms Tidal.Letter.Tilt.from_signal
#print axioms Tidal.Letter.Actual.plateau
#print axioms Tidal.Letter.Actual.during
#print axioms Tidal.Letter.Actual.complex_sample
#print axioms Tidal.Letter.Tilt.triangle
#print axioms Tidal.Letter.Tilt.control
#print axioms Tidal.Letter.Tilt.signal_size
#print axioms Tidal.Letter.Actual.safe_band
#print axioms Tidal.Letter.Actual.band_area
#print axioms Tidal.Letter.Actual.stable_reading
#print axioms Tidal.Letter.Actual.instrument_error
#print axioms Tidal.Letter.Actual.error_budget
#print axioms Tidal.Letter.Actual.from_report
#print axioms Tidal.Letter.Actual.interval_snapshot
#print axioms Tidal.Letter.Actual.any_instant
#print axioms Tidal.Letter.Span.factor
#print axioms Tidal.Letter.Span.fast
#print axioms Tidal.Letter.Span.angular
#print axioms Tidal.Letter.Span.compare
#print axioms Tidal.Letter.Span.lifetime
#print axioms Tidal.Letter.Logbook.lifetime_rates
#print axioms Tidal.Letter.Logbook.window
#print axioms Tidal.Letter.Logbook.split
#print axioms Tidal.Letter.Span.Indicates.minimum
#print axioms Tidal.Letter.Span.Indicates.maximum
#print axioms Tidal.Letter.Span.schedule
#print axioms Tidal.Letter.Actual.duration
#print axioms Tidal.Letter.Actual.trigger
#print axioms Tidal.Letter.Actual.timed
#print axioms Tidal.Letter.Span.widths
#print axioms Tidal.Letter.Span.extremes
#print axioms Tidal.March.local_solution
#print axioms Tidal.March.single
#print axioms Tidal.March.global_solution
#print axioms Tidal.AreaWave.Slab.propagate
#print axioms Tidal.AreaWave.Slab.basic
#print axioms Tidal.AreaWave.Slab.adjusted
#print axioms Tidal.AreaWave.Slab.log_speed
#print axioms Tidal.AreaWave.controlled
#print axioms Tidal.AreaWave.global_wave
#print axioms Tidal.AreaWave.prepare
#print axioms Tidal.AreaWave.Frame.y_equal
#print axioms Tidal.AreaWave.Frame.z_equal
#print axioms Tidal.AreaWave.Frame.satisfies
#print axioms Tidal.AreaWave.Frame.slice
#print axioms Tidal.AreaWave.existence
#print axioms Tidal.Dial.extremes
#print axioms Tidal.Dial.ratios
#print axioms Tidal.Dial.triad
#print axioms Tidal.Dial.intensity
#print axioms Tidal.Dial.powers
#print axioms Tidal.Dial.center
#print axioms Tidal.Dial.calibrate
#print axioms Tidal.Dial.pull
#print axioms Tidal.Dial.cost
#print axioms Tidal.Dial.predict
#print axioms Tidal.Letter.Logbook.Zoom.indicates
#print axioms Tidal.Letter.same_shape
#print axioms Tidal.Letter.gaps
#print axioms Tidal.Letter.distance_eq
#print axioms Tidal.Letter.Actual.sample_clock
#print axioms Tidal.Letter.Actual.five_readings
#print axioms Tidal.Letter.Actual.noisy_trigger
#print axioms Tidal.Letter.Actual.noisy_timed
#print axioms Tidal.Dial.recover
#print axioms Tidal.Dial.detect
#print axioms Tidal.Dial.still
#print axioms Tidal.Dial.bare
#print axioms Tidal.Dial.quiet
#print axioms Tidal.Letter.Actual.measured_time
#print axioms Tidal.Letter.Actual.scheduled_sample
#print axioms Tidal.Letter.Tilt.ceiling
#print axioms Tidal.Letter.Actual.clearance_bound
#print axioms Tidal.Letter.Actual.clearance_ceiling
#print axioms Tidal.Letter.Tilt.response
#print axioms Tidal.Letter.Actual.protection
#print axioms Tidal.Letter.Actual.level_range
#print axioms Tidal.Letter.Tilt.level_rate
#print axioms Tidal.Letter.Tilt.growth
#print axioms Tidal.Letter.Tilt.small
#print axioms Tidal.Letter.Logbook.consume
#print axioms Tidal.Letter.Actual.prescribed
#print axioms Tidal.Letter.Actual.universal
#print axioms Tidal.Letter.log_length
#print axioms Tidal.Letter.Actual.photo
#print axioms Tidal.Letter.Actual.schedule
#print axioms Tidal.Letter.Scan.count
#print axioms Tidal.Letter.Readings.marked
#print axioms Tidal.Letter.Readings.by_time
#print axioms Tidal.Letter.Readings.bits
#print axioms Tidal.Letter.Readings.gap
#print axioms Tidal.Letter.Readings.relocate
#print axioms Tidal.Letter.Readings.sampled
#print axioms Tidal.Letter.Readings.digits
#print axioms Tidal.Letter.Scan.test
#print axioms Tidal.Letter.Family.Pairing.scans
#print axioms Tidal.Letter.exists_signal_jump
#print axioms Tidal.Letter.Scan.shift
#print axioms Tidal.Letter.Scan.Later.start
#print axioms Tidal.Letter.Scan.Later.curve
#print axioms Tidal.Letter.Scan.Later.test
#print axioms Tidal.Letter.Sensor.energy
#print axioms Tidal.Letter.Sensor.inverse
#print axioms Tidal.Letter.Sensor.reduce
#print axioms Tidal.Letter.Sensor.sign
#print axioms Tidal.Letter.Sensor.middle
#print axioms Tidal.Letter.Sensor.sorted
#print axioms Tidal.Letter.Sensor.ratio
#print axioms Tidal.Letter.Sensor.stability
#print axioms Tidal.Letter.Sensor.moments
#print axioms Tidal.Letter.Sensor.noise
#print axioms Tidal.Letter.Sensor.transmit
#print axioms Tidal.Letter.Sensor.capture
#print axioms Tidal.Letter.Sensor.resolution
#print axioms Tidal.Letter.Sensor.Shot.window
#print axioms Tidal.Letter.Sensor.adjacent
#print axioms Tidal.Letter.Sensor.Aligned.bit
#print axioms Tidal.Letter.Sensor.Aligned.step
#print axioms Tidal.Letter.Sensor.Aligned.block
#print axioms Tidal.Letter.Sensor.close
#print axioms Tidal.Letter.Sensor.powers
#print axioms Tidal.Letter.Sensor.accurate
#print axioms Tidal.Letter.Sensor.uniform
#print axioms Tidal.Letter.Sensor.Tape.regularly
#print axioms Tidal.Letter.Sensor.Tape.available
#print axioms Tidal.Letter.Sensor.Tape.Covers.recovers
#print axioms Tidal.Letter.Family.intermittent
#print axioms Tidal.Letter.from_roots
#print axioms Tidal.Watch.Regular.guard
#print axioms Tidal.Watch.price
#print axioms Tidal.Watch.Readout.ceiling
#print axioms Tidal.Watch.Regular.lower
#print axioms Tidal.Watch.Regular.coarse
#print axioms Tidal.Watch.Regular.burst
#print axioms Tidal.Letter.Sensor.later
#print axioms Tidal.Letter.Sensor.accuracy
#print axioms Tidal.Letter.Sensor.decode
#print axioms Tidal.Letter.Sensor.reach
#print axioms Tidal.Letter.Sensor.Tape.Covers.samples
#print axioms Tidal.Letter.Sensor.Tape.Samples.recovers
#print axioms Tidal.Letter.Sensor.Tape.reuse_samples
#print axioms Tidal.Letter.Sensor.Tape.scheduled
#print axioms Tidal.Letter.Sensor.Tape.possible
#print axioms Tidal.Letter.Family.Pairing.sites
#print axioms Tidal.Letter.Law.controls
#print axioms Tidal.Letter.Family.sparse
#print axioms Tidal.Watch.magnification
#print axioms Tidal.Watch.expansion_bounds
#print axioms Tidal.Watch.Bracket.predict
#print axioms Tidal.Watch.Shared.bracket
#print axioms Tidal.Watch.ScalePair.contrast
#print axioms Tidal.Watch.Balance.index
#print axioms Tidal.Watch.Bracket.round
#print axioms Tidal.Watch.Shared.balance
#print axioms Tidal.Letter.Sensor.square
#print axioms Tidal.Letter.Family.scales
#print axioms Tidal.Letter.Family.Pairing.images
#print axioms Tidal.Letter.Family.Pairing.available
#print axioms Tidal.Letter.Family.sampled
#print axioms Tidal.Letter.Sensor.Predicts.index
#print axioms Tidal.Letter.Family.tolerance
#print axioms Tidal.Watch.Shared.ledger
#print axioms Tidal.Watch.Shared.trade
#print axioms Tidal.Watch.Shared.early
#print axioms Tidal.Letter.Family.early
#print axioms Tidal.Letter.Family.precision
#print axioms Tidal.Letter.Law.by_gap
#print axioms Tidal.Letter.Family.forecast
#print axioms Tidal.Watch.ScalePair.of_bounds
#print axioms Tidal.Watch.time_nonneg
#print axioms Tidal.Letter.Scan.best_attained
#print axioms Tidal.Letter.Scan.minimum_deletions
#print axioms Tidal.Letter.Scan.exact_iff
#print axioms Tidal.Letter.best_eq
#print axioms Tidal.Letter.removals_eq
#print axioms Tidal.Letter.repair
#print axioms Tidal.Crossover.Track.floor
#print axioms Tidal.Crossover.Track.optimal
#print axioms Tidal.Crossover.Track.envelope
#print axioms Tidal.Letter.Law.best
#print axioms Tidal.Crossover.Track.erasure
#print axioms Tidal.Crossover.Track.after_first
#print axioms Tidal.Letter.Law.removal_limit
#print axioms Tidal.Letter.Law.removal_curve
#print axioms Tidal.Letter.Law.removal_after
#print axioms Tidal.Letter.Law.postpone
#print axioms Tidal.Letter.Law.edits
#print axioms Tidal.Letter.Family.Pairing.edits
#print axioms Tidal.Crossover.Track.profile
#print axioms Tidal.Crossover.Track.change
#print axioms Tidal.Crossover.Track.onset
#print axioms Tidal.Letter.Family.Pairing.mixture
#print axioms Tidal.Letter.Law.onset
#print axioms Tidal.Letter.Scan.EditLaw.stopping
#print axioms Tidal.Letter.Family.Pairing.cutoff_edits
#print axioms Tidal.Fluctuation.branch_cut
#print axioms Tidal.Fluctuation.hamming_branch
#print axioms Tidal.Fluctuation.Stable.step
#print axioms Tidal.Fluctuation.Stable.moment
#print axioms Tidal.Fluctuation.Sensitive.moment
#print axioms Tidal.Fluctuation.Sensitive.centered_bound
#print axioms Tidal.Fluctuation.concentration
#print axioms Tidal.Fluctuation.word_score
#print axioms Tidal.Fluctuation.expected_word
#print axioms Tidal.Fluctuation.simultaneous
#print axioms Tidal.Fluctuation.word_coordinate
#print axioms Tidal.Deviation.Label.variation_of
#print axioms Tidal.Crossover.fair_rate
#print axioms Tidal.Subsequence.appending
#print axioms Tidal.Subsequence.cancellation
#print axioms Tidal.Subsequence.realize_match
#print axioms Tidal.Subsequence.exact_price
#print axioms Tidal.Subsequence.with_errors
#print axioms Tidal.Subsequence.sensitive
#print axioms Tidal.Subsequence.subadditive
#print axioms Tidal.Subsequence.converges
#print axioms Tidal.Subsequence.upper
#print axioms Tidal.Subsequence.rate
#print axioms Tidal.Subsequence.almost
#print axioms Tidal.Subsequence.avg_inverse
#print axioms Tidal.Subsequence.tail_flip
#print axioms Tidal.Subsequence.near_flip
#print axioms Tidal.Subsequence.flipRate_bounds
#print axioms Tidal.Subsequence.given_bits
#print axioms Tidal.Subsequence.previous
#print axioms Tidal.Subsequence.pair_odds
#print axioms Tidal.Subsequence.Reward.hit
#print axioms Tidal.Subsequence.Reward.miss
#print axioms Tidal.Subsequence.budget
#print axioms Tidal.Subsequence.dominate
#print axioms Tidal.Subsequence.moment_bound
#print axioms Tidal.Subsequence.lower
#print axioms Tidal.Subsequence.one_tenth
#print axioms Tidal.Subsequence.common
#print axioms Tidal.Subsequence.dual_count
#print axioms Tidal.Subsequence.freq_step
#print axioms Tidal.Subsequence.turns
#print axioms Tidal.Subsequence.run_bound
#print axioms Tidal.Subsequence.two_sevenths
#print axioms Tidal.Crossover.Track.price_tail
#print axioms Tidal.Crossover.Fair.uncut
#print axioms Tidal.Subsequence.price_range
#print axioms Tidal.Subsequence.typical
#print axioms Tidal.Crossover.Track.erase_bound
#print axioms Tidal.Echo.full
#print axioms Tidal.Echo.twins
#print axioms Tidal.Echo.flexible_phase
#print axioms Tidal.Echo.visits
#print axioms Tidal.Echo.all_tails
#print axioms Tidal.Echo.freedom
#print axioms Tidal.Echo.dense
#print axioms Tidal.Echo.side
#print axioms Tidal.Echo.rule
#print axioms Tidal.Echo.one_change
#print axioms Tidal.Echo.isolated
#print axioms Tidal.Echo.constant_prefix
#print axioms Tidal.Echo.branching
#print axioms Tidal.Echo.closed_quiet
#print axioms Tidal.Echo.avoid
#print axioms Tidal.Echo.silent
#print axioms Tidal.Echo.oscillation
#print axioms Tidal.Echo.Joins.limit
#print axioms Tidal.Echo.fill
#print axioms Tidal.Echo.lag
#print axioms Tidal.Echo.spectrum
#print axioms Tidal.Echo.alternatives
#print axioms Tidal.Echo.Station.scan
#print axioms Tidal.Echo.transplant
#print axioms Tidal.Echo.separate
#print axioms Tidal.Echo.network
#print axioms Tidal.Echo.support
#print axioms Tidal.Echo.shrink
#print axioms Tidal.Echo.select
#print axioms Tidal.Echo.diverge
#print axioms Tidal.Echo.Uniform.resolution
#print axioms Tidal.Echo.Uniform.early
#print axioms Tidal.Echo.Uniform.lifetime
#print axioms Tidal.Echo.Uniform.clocks
#print axioms Tidal.Echo.Uniform.detect
#print axioms Tidal.Echo.Available.outcomes
#print axioms Tidal.Echo.Available.network
#print axioms Tidal.Echo.outcomes
#print axioms Tidal.Echo.experiments
#print axioms Tidal.Echo.exists_exceptions
#print axioms Tidal.Echo.Outcomes.nearby
#print axioms Tidal.Alert.between
#print axioms Tidal.Alert.certain_iff
#print axioms Tidal.Alert.finite
#print axioms Tidal.Alert.certain.of_bound
#print axioms Tidal.Alert.certain.read
#print axioms Tidal.Alert.transfer
#print axioms Tidal.Alert.found_iff
#print axioms Tidal.Alert.Found.apart
#print axioms Tidal.Alert.signal
#print axioms Tidal.Alert.Covered.ready
#print axioms Tidal.Alert.price
#print axioms Tidal.Alert.lengths
#print axioms Tidal.Alert.binary
#print axioms Tidal.Alert.fixed
#print axioms Tidal.Alert.Comparison.fixed
#print axioms Tidal.Alert.Comparison.one
#print axioms Tidal.Alert.Comparison.precision
#print axioms Tidal.Alert.slot_bounds
#print axioms Tidal.Alert.slot_late
#print axioms Tidal.Alert.slot_small
#print axioms Tidal.Alert.Comparison.early
#print axioms Tidal.Alert.Comparison.stop
#print axioms Tidal.Alert.available
#print axioms Tidal.Alert.calibration
#print axioms Tidal.Alert.Comparison.measure
#print axioms Tidal.Alert.along
#print axioms Tidal.Alert.joint
#print axioms Tidal.Alert.Predict.enlarge
#print axioms Tidal.Alert.both
#print axioms Tidal.Alert.every
#print axioms Tidal.Alert.site
#print axioms Tidal.Alert.consecutive
#print axioms Tidal.Alert.heard
#print axioms Tidal.Echo.of_section
#print axioms Tidal.Echo.paired_meas
#print axioms Tidal.Resolution.danger_meas
#print axioms Tidal.Resolution.cross
#print axioms Tidal.Resolution.caught
#print axioms Tidal.Resolution.width
#print axioms Tidal.Resolution.avoids
#print axioms Tidal.Resolution.protects
#print axioms Tidal.Resolution.exceed
#print axioms Tidal.Resolution.stretch
#print axioms Tidal.Resolution.interval
#print axioms Tidal.Resolution.adjacent
#print axioms Tidal.Resolution.width_one
#print axioms Tidal.Resolution.loss
#print axioms Tidal.Resolution.denom_top
#print axioms Tidal.Resolution.diameter
#print axioms Tidal.Resolution.radii
#print axioms Tidal.Resolution.density
#print axioms Tidal.Resolution.pair
#print axioms Tidal.Resolution.high
#print axioms Tidal.Resolution.Swap.silent
#print axioms Tidal.Resolution.tail_gap
#print axioms Tidal.Resolution.Swap.distance
#print axioms Tidal.Resolution.agreement
#print axioms Tidal.Resolution.close
#print axioms Tidal.Resolution.measurable_ahead
#print axioms Tidal.Resolution.jump_meas
#print axioms Tidal.Resolution.recur
#print axioms Tidal.Resolution.Jump.witness
#print axioms Tidal.Resolution.small
#print axioms Tidal.Resolution.Swap.at_index
#print axioms Tidal.Resolution.quiet
#print axioms Tidal.Resolution.fiber
#print axioms Tidal.Resolution.separated
#print axioms Tidal.Resolution.exclusive
#print axioms Tidal.Resolution.sharp
#print axioms Tidal.Resolution.observed
#print axioms Tidal.Resolution.count_gt
#print axioms Tidal.Resolution.log_count
#print axioms Tidal.Resolution.gauge_scale
#print axioms Tidal.Resolution.gauge_sum
#print axioms Tidal.Resolution.excess_eq
#print axioms Tidal.Resolution.edge_of_tests
#print axioms Tidal.Resolution.edge
#print axioms Tidal.Resolution.first
#print axioms Tidal.Resolution.agree
#print axioms Tidal.Resolution.shared_top
#print axioms Tidal.Resolution.square_scale
#print axioms Tidal.Resolution.shells
#print axioms Tidal.Resolution.slices
#print axioms Tidal.Resolution.Shell.bound
#print axioms Tidal.Resolution.Shell.starts
#print axioms Tidal.Resolution.Slices.locate
#print axioms Tidal.Resolution.Shell.predict
#print axioms Tidal.Resolution.recorded
#print axioms Tidal.Streak.Near.symm
#print axioms Tidal.Streak.Near.distinct
#print axioms Tidal.Streak.Near.spec
#print axioms Tidal.Streak.Near.swap
#print axioms Tidal.Streak.Near.small
#print axioms Tidal.Streak.Near.large
#print axioms Tidal.Streak.above
#print axioms Tidal.Streak.alarm_first
#print axioms Tidal.Streak.Near.clock
#print axioms Tidal.Streak.Near.locate
#print axioms Tidal.Streak.comparison
#print axioms Tidal.Streak.rate_pos
#print axioms Tidal.Streak.weight_pos
#print axioms Tidal.Streak.weight_bounds
#print axioms Tidal.Streak.weight_step
#print axioms Tidal.Streak.linear
#print axioms Tidal.Streak.timing
#print axioms Tidal.Streak.matching
#print axioms Tidal.Streak.anchor
#print axioms Tidal.Streak.twin
#print axioms Tidal.Streak.run
#print axioms Tidal.Streak.center
#print axioms Tidal.Streak.in_two
#print axioms Tidal.Streak.through
#print axioms Tidal.Streak.terminal
#print axioms Tidal.Streak.Near.reached
#print axioms Tidal.Streak.Near.band
#print axioms Tidal.Streak.Near.ceiling
#print axioms Tidal.Streak.returns
#print axioms Tidal.Streak.pin_bounds
#print axioms Tidal.Streak.Sign.side
#print axioms Tidal.Streak.inside
#print axioms Tidal.Streak.target_size
#print axioms Tidal.Streak.aim
#print axioms Tidal.Streak.approach
#print axioms Tidal.Streak.full_inter
#print axioms Tidal.Streak.full_band
#print axioms Tidal.Streak.orientation
#print axioms Tidal.Streak.monotone
#print axioms Tidal.Streak.cut
#print axioms Tidal.Streak.Near.over
#print axioms Tidal.Streak.width_zero
#print axioms Tidal.Streak.avoids
#print axioms Tidal.Streak.margin
#print axioms Tidal.Streak.protected_bits
#print axioms Tidal.Streak.protected_on
#print axioms Tidal.Streak.slack_pos
#print axioms Tidal.Streak.cost_nonneg
#print axioms Tidal.Streak.Near.burst
#print axioms Tidal.Streak.signs
#print axioms Tidal.Streak.bursts
#print axioms Tidal.Streak.Near.cap
#print axioms Tidal.Streak.bounded_on
#print axioms Tidal.Streak.excluded
#print axioms Tidal.Streak.test
#print axioms Tidal.Streak.edge_eq
#print axioms Tidal.Streak.Cap.mono
#print axioms Tidal.Streak.sharp
#print axioms Tidal.Streak.level_top
#print axioms Tidal.Streak.after_time
#print axioms Tidal.Streak.Near.earlier
#print axioms Tidal.Streak.shared_le
#print axioms Tidal.Streak.Sharp.amplitude
#print axioms Tidal.Streak.level_bound
#print axioms Tidal.Streak.Burst.mono
#print axioms Tidal.Streak.Sharp.unavoidable
#print axioms Tidal.Streak.Burst.window
#print axioms Tidal.Streak.law
#print axioms Tidal.Streak.joint
#print axioms Tidal.Streak.reading
#print axioms Tidal.Streak.exists_streaks
#print axioms Tidal.Fresh.split_of
#print axioms Tidal.Fresh.marked
#print axioms Tidal.Fresh.disjoint
#print axioms Tidal.Fresh.packing
#print axioms Tidal.Fresh.measurable_sweep
#print axioms Tidal.Fresh.cover
#print axioms Tidal.Fresh.sweep_bound
#print axioms Tidal.Fresh.late
#print axioms Tidal.Fresh.volume_bound
#print axioms Tidal.Fresh.transfer
#print axioms Tidal.Fresh.misses_range
#print axioms Tidal.Fresh.diff_eq
#print axioms Tidal.Fresh.diff_meas
#print axioms Tidal.Fresh.sensitive
#print axioms Tidal.Fresh.mean
#print axioms Tidal.Fresh.one_bound
#print axioms Tidal.Fresh.cap
#print axioms Tidal.Fresh.uniform
#print axioms Tidal.Fresh.vanishing
#print axioms Tidal.Fresh.combine
#print axioms Tidal.Fresh.schedule
#print axioms Tidal.Fresh.next_top
#print axioms Tidal.Fresh.tail
#print axioms Tidal.Fresh.identity
#print axioms Tidal.Fresh.plus
#print axioms Tidal.Fresh.range
#print axioms Tidal.Fresh.cut
#print axioms Tidal.Fresh.Balance.before
#print axioms Tidal.Fresh.Balance.prepend
#print axioms Tidal.Fresh.after_join
#print axioms Tidal.Fresh.Balance.skip
#print axioms Tidal.Fresh.Balance.lag
#print axioms Tidal.Fresh.Balance.mono
#print axioms Tidal.Fresh.Balance.after
#print axioms Tidal.Fresh.opening
#print axioms Tidal.Fresh.Opening.full
#print axioms Tidal.Fresh.Opening.ordinary
#print axioms Tidal.Fresh.Opening.every
#print axioms Tidal.Fresh.fits_omit
#print axioms Tidal.Fresh.Opening.slip
#print axioms Tidal.Fresh.attained
#print axioms Tidal.Fresh.normalized
#print axioms Tidal.Fresh.Opening.bound
#print axioms Tidal.Fresh.readout
#print axioms Tidal.Fresh.Opening.move
#print axioms Tidal.Fresh.Opening.best
#print axioms Tidal.Fresh.Opening.fill
#print axioms Tidal.Fresh.band
#print axioms Tidal.Fresh.scaled
#print axioms Tidal.Fresh.Opening.profile
#print axioms Tidal.Fresh.Balance.recenter
#print axioms Tidal.Fresh.calm_start
#print axioms Tidal.Fresh.transition
#print axioms Tidal.Fresh.Balance.first
#print axioms Tidal.Fresh.local_law
#print axioms Tidal.Fresh.Transition.mono
#print axioms Tidal.Fresh.threshold_le
#print axioms Tidal.Fresh.threshold_top
#print axioms Tidal.Fresh.possible
#print axioms Tidal.Fresh.signals
#print axioms Tidal.Fresh.exists_windows
#print axioms Tidal.Fresh.sections
#print axioms Tidal.Fan.net
#print axioms Tidal.Fan.reach
#print axioms Tidal.Fan.branch_ball
#print axioms Tidal.Fan.to_target
#print axioms Tidal.Fan.next_mem
#print axioms Tidal.Fan.ahead
#print axioms Tidal.Fan.flip
#print axioms Tidal.Fan.prior
#print axioms Tidal.Fan.shorten
#print axioms Tidal.Fan.stop
#print axioms Tidal.Fan.shrink
#print axioms Tidal.Fan.choices
#print axioms Tidal.Fan.scale_pos
#print axioms Tidal.Fan.width
#print axioms Tidal.Fan.clip
#print axioms Tidal.Fan.floor
#print axioms Tidal.Fan.ceiling
#print axioms Tidal.Fan.upper
#print axioms Tidal.Fan.affordable
#print axioms Tidal.Fan.curve
#print axioms Tidal.Fan.curve_lower
#print axioms Tidal.Fan.limit
#print axioms Tidal.Fan.all_curves
#print axioms Tidal.Fan.compatible
#print axioms Tidal.Fan.exists_spectrum
#print axioms Tidal.Alert.certain.prefix
#print axioms Tidal.Alert.Input.found
#print axioms Tidal.Alert.Input.index
#print axioms Tidal.Alert.Input.earlier
#print axioms Tidal.Alert.combine
#print axioms Tidal.Alert.simultaneous
#print axioms Tidal.Letter.Actual.matrices
#print axioms Tidal.Letter.exists_assembly_for
#print axioms Tidal.Letter.exists_assembled_letter_for
#print axioms Tidal.Letter.exists_assembled_letter
#print axioms Tidal.Letter.Assembly.rate_zero
#print axioms Tidal.Letter.Assembly.rate_mem
#print axioms Tidal.Letter.Assembly.forecast
#print axioms Tidal.Letter.Assembly.Aligned.left
#print axioms Tidal.Letter.Assembly.Aligned.right
#print axioms Tidal.Letter.Assembly.Aligned.original
#print axioms Tidal.Letter.Assembly.Aligned.pairing
#print axioms Tidal.Letter.Assembly.Aligned.west
#print axioms Tidal.Letter.Assembly.Aligned.east
#print axioms Tidal.Letter.Assembly.Aligned.copies
#print axioms Tidal.Letter.Assembly.Aligned.available
#print axioms Tidal.Letter.Assembly.Aligned.comparison
#print axioms Tidal.Letter.Assembly.Aligned.recordings
#print axioms Tidal.Letter.Assembly.Aligned.ordinary
#print axioms Tidal.Letter.Assembly.Aligned.alarms
#print axioms Tidal.Fan.away
#print axioms Tidal.Fan.directed
#print axioms Tidal.Fan.access
#print axioms Tidal.Fan.Access.aim
#print axioms Tidal.Fan.branch_near
#print axioms Tidal.Alert.section_for
#print axioms Tidal.Pattern.center_digit
#print axioms Tidal.Pattern.code_point
#print axioms Tidal.Pattern.run_iff
#print axioms Tidal.Pattern.chance_pos
#print axioms Tidal.Pattern.normal
#print axioms Tidal.Pattern.choose_parity
#print axioms Tidal.Pattern.target_point
#print axioms Tidal.Pattern.symbol
#print axioms Tidal.Pattern.target_side
#print axioms Tidal.Pattern.protected_word
#print axioms Tidal.Pattern.runs
#print axioms Tidal.Pattern.digit_true
#print axioms Tidal.Pattern.at_split
#print axioms Tidal.Pattern.written
#print axioms Tidal.Pattern.freedom
#print axioms Tidal.Pattern.encode_eq
#print axioms Tidal.Pattern.weaken
#print axioms Tidal.Pattern.Freedom.write
#print axioms Tidal.Pattern.Freedom.band
#print axioms Tidal.Pattern.Freedom.bands
#print axioms Tidal.Pattern.Freedom.staircase
#print axioms Tidal.Pattern.min_eq
#print axioms Tidal.Pattern.miss_prefix
#print axioms Tidal.Pattern.Staircase.grid
#print axioms Tidal.Pattern.Staircase.limits
#print axioms Tidal.Pattern.Staircase.failure
#print axioms Tidal.Letter.Assembly.Aligned.patterns
#print axioms Tidal.Scale.coord_bounds
#print axioms Tidal.Scale.vanishing
#print axioms Tidal.Scale.reading
#print axioms Tidal.Scale.calibrated
#print axioms Tidal.Scale.Calibrated.restrict
#print axioms Tidal.Scale.Calibrated.absolute
#print axioms Tidal.Scale.Calibrated.bounds
#print axioms Tidal.Scale.Calibrated.oriented
#print axioms Tidal.Scale.prefix_difference
#print axioms Tidal.Scale.volume_eq
#print axioms Tidal.Scale.endpoint
#print axioms Tidal.Scale.advance_two
#print axioms Tidal.Scale.denom_two
#print axioms Tidal.Scale.halve
#print axioms Tidal.Scale.decay
#print axioms Tidal.Scale.advance
#print axioms Tidal.Scale.space_inside
#print axioms Tidal.Scale.margins
#print axioms Tidal.Scale.inside
#print axioms Tidal.Scale.protected_sum
#print axioms Tidal.Scale.advance_length
#print axioms Tidal.Scale.Calibrated.separation
#print axioms Tidal.Scale.Separation.shell
#print axioms Tidal.Scale.Separation.window
#print axioms Tidal.Scale.Separation.locate
#print axioms Tidal.Scale.recorded
#print axioms Tidal.Scale.Calibrated.order
#print axioms Tidal.Scale.finite
#print axioms Tidal.Scale.midpoint_eq
#print axioms Tidal.Scale.center
#print axioms Tidal.Scale.comparison
#print axioms Tidal.Scale.Calibrated.recover
#print axioms Tidal.Scale.half
#print axioms Tidal.Scale.limit
#print axioms Tidal.Letter.Assembly.Aligned.precision
#print axioms Tidal.Scale.Supply.extend
#print axioms Tidal.Scale.Supply.interval
#print axioms Tidal.Scale.Supply.missed_lt
#print axioms Tidal.Scale.Supply.common
#print axioms Tidal.Scale.Supply.available
#print axioms Tidal.Scale.either_offset
#print axioms Tidal.Scale.hits
#print axioms Tidal.Scale.share_pos
#print axioms Tidal.Scale.signed
#print axioms Tidal.Scale.head
#print axioms Tidal.Scale.common_prefix
#print axioms Tidal.Scale.distance
#print axioms Tidal.Scale.supply_gap
#print axioms Tidal.Scale.strong_gap
#print axioms Tidal.Scale.split_eq
#print axioms Tidal.Scale.coarse
#print axioms Tidal.Scale.early
#print axioms Tidal.Scale.quick
#print axioms Tidal.Scale.continuant_four
#print axioms Tidal.Scale.tiny
#print axioms Tidal.Scale.four_bounds
#print axioms Tidal.Scale.two_bounds
#print axioms Tidal.Scale.below_four
#print axioms Tidal.Scale.slow
#print axioms Tidal.Scale.symbols
#print axioms Tidal.Scale.blind
#print axioms Tidal.Scale.last_digit
#print axioms Tidal.Scale.from_left
#print axioms Tidal.Scale.close_form
#print axioms Tidal.Scale.from_right
#print axioms Tidal.Scale.farther
#print axioms Tidal.Scale.factor
#print axioms Tidal.Scale.ambiguous
#print axioms Tidal.Scale.sharp
#print axioms Tidal.Scale.ambiguous_failure
#print axioms Tidal.Scale.Sharp.failure
#print axioms Tidal.Letter.Assembly.Aligned.limits
#print axioms Tidal.Scale.width_eq
#print axioms Tidal.Scale.integer_test
#print axioms Tidal.Scale.width_congr
#print axioms Tidal.Scale.varying
#print axioms Tidal.Scale.Calibrated.gap
#print axioms Tidal.Scale.Calibrated.localize
#print axioms Tidal.Scale.only_counts
#print axioms Tidal.Scale.Local.timely
#print axioms Tidal.Solo.ratio
#print axioms Tidal.Solo.legal
#print axioms Tidal.Solo.count
#print axioms Tidal.Solo.base
#print axioms Tidal.Solo.legal_variant
#print axioms Tidal.Solo.far
#print axioms Tidal.Solo.step
#print axioms Tidal.Solo.separation
#print axioms Tidal.Solo.pulse
#print axioms Tidal.Solo.starts
#print axioms Tidal.Solo.bounds
#print axioms Tidal.Solo.original
#print axioms Tidal.Solo.large
#print axioms Tidal.Solo.right_of_cut
#print axioms Tidal.Solo.crossing
#print axioms Tidal.Solo.one
#print axioms Tidal.Solo.three
#print axioms Tidal.Solo.translate
#print axioms Tidal.Solo.falling
#print axioms Tidal.Solo.spacing
#print axioms Tidal.Solo.shift_bound
#print axioms Tidal.Solo.bracket
#print axioms Tidal.Solo.across
#print axioms Tidal.Solo.menu
#print axioms Tidal.Solo.realize
#print axioms Tidal.Solo.examples
#print axioms Tidal.Solo.Alternative.indistinguishable
#print axioms Tidal.Solo.Alternative.failure
#print axioms Tidal.Solo.Alternative.forced
#print axioms Tidal.Solo.Alternative.rings
#print axioms Tidal.Solo.hard
#print axioms Tidal.Percentile.law_step
#print axioms Tidal.Percentile.compare
#print axioms Tidal.Percentile.Fits.transfer
#print axioms Tidal.Percentile.Fits.restrict
#print axioms Tidal.Percentile.Fits.positions
#print axioms Tidal.Percentile.surplus
#print axioms Tidal.Percentile.best
#print axioms Tidal.Percentile.margin
#print axioms Tidal.Percentile.rectangle
#print axioms Tidal.Percentile.mass_mono
#print axioms Tidal.Percentile.rank_lip
#print axioms Tidal.Percentile.fine
#print axioms Tidal.Percentile.Fine.pair_close
#print axioms Tidal.Percentile.test_bound
#print axioms Tidal.Percentile.probability
#print axioms Tidal.Percentile.Fine.bound
#print axioms Tidal.Percentile.Fine.stream
#print axioms Tidal.Percentile.blocks
#print axioms Tidal.Percentile.weight_eq
#print axioms Tidal.Percentile.weight_unit
#print axioms Tidal.Percentile.recorded
#print axioms Tidal.Percentile.distance
#print axioms Tidal.Percentile.windows
#print axioms Tidal.Percentile.removed
#print axioms Tidal.Percentile.rising
#print axioms Tidal.Percentile.falling
#print axioms Tidal.Percentile.log_rising
#print axioms Tidal.Percentile.scale_eq
#print axioms Tidal.Percentile.score_unit
#print axioms Tidal.Percentile.order
#print axioms Tidal.Percentile.at_mark
#print axioms Tidal.Percentile.measured
#print axioms Tidal.Percentile.relabel
#print axioms Tidal.Percentile.Result.relabel
#print axioms Tidal.Percentile.signal
#print axioms Tidal.Letter.Assembly.Aligned.percentiles
#print axioms Tidal.Percentile.Result.peak
#print axioms Tidal.Percentile.Fits.shift
#print axioms Tidal.Percentile.Signal.shift
#print axioms Tidal.Percentile.stopping
#print axioms Tidal.Letter.Assembly.Aligned.distribution
#print axioms Tidal.Sampling.information_eq
#print axioms Tidal.Sampling.sensitivity
#print axioms Tidal.Sampling.split_total
#print axioms Tidal.Sampling.refine_total
#print axioms Tidal.Sampling.changes_bound
#print axioms Tidal.Sampling.sensitive
#print axioms Tidal.Sampling.collision
#print axioms Tidal.Sampling.match_far
#print axioms Tidal.Sampling.match_bound
#print axioms Tidal.Sampling.meanError_small
#print axioms Tidal.Sampling.sample_error
#print axioms Tidal.Sampling.expected
#print axioms Tidal.Sampling.deviation
#print axioms Tidal.Sampling.reliable_tests
#print axioms Tidal.Sampling.usual
#print axioms Tidal.Sampling.checked_entropy
#print axioms Tidal.Sampling.joint_split
#print axioms Tidal.Sampling.copied
#print axioms Tidal.Sampling.both_checked
#print axioms Tidal.Sampling.track_tests
#print axioms Tidal.Sampling.changing
#print axioms Tidal.Sampling.contrast_eq
#print axioms Tidal.Sampling.full_contrast
#print axioms Tidal.Sampling.no_contrast
#print axioms Tidal.Sampling.separated
#print axioms Tidal.Sampling.transition
#print axioms Tidal.Sampling.measured_eq
#print axioms Tidal.Sampling.local_measurement
#print axioms Tidal.Sampling.end_effect
#print axioms Tidal.Sampling.stopping
#print axioms Tidal.Letter.Readings.recorded
#print axioms Tidal.Letter.Readings.completed
#print axioms Tidal.Letter.Readings.retained
#print axioms Tidal.Letter.Readings.retained_length
#print axioms Tidal.Sampling.process
#print axioms Tidal.Sampling.nonnegative
#print axioms Tidal.Sampling.upper
#print axioms Tidal.Sampling.window_errors
#print axioms Tidal.Sampling.stability
#print axioms Tidal.Sampling.monotone_blocks
#print axioms Tidal.Sampling.robust
#print axioms Tidal.Sampling.reliable
#print axioms Tidal.Sampling.Reliable.exact
#print axioms Tidal.Sampling.tags
#print axioms Tidal.Sampling.tagged_label
#print axioms Tidal.Sampling.false_signal
#print axioms Tidal.Sampling.bias
#print axioms Tidal.Sampling.necessary
#print axioms Tidal.Sampling.sharp
#print axioms Tidal.Letter.Assembly.Aligned.estimate
#print axioms Tidal.Letter.Assembly.Aligned.at_stop
#print axioms Tidal.Letter.Assembly.Aligned.information
#print axioms Tidal.Letter.Assembly.Information.sharp
#print axioms Tidal.Letter.Readings.restricted
#print axioms Tidal.Letter.Readings.transitions
#print axioms Tidal.Letter.Readings.recorded_prefix
#print axioms Tidal.Alert.rounds
#print axioms Tidal.Alert.Rounds.measured
#print axioms Tidal.Letter.Actual.bit_input
#print axioms Tidal.Letter.Family.Pairing.exact_images
#print axioms Tidal.Letter.Family.Pairing.bit_images
#print axioms Tidal.Letter.Sensor.was_later
#print axioms Tidal.Letter.Sensor.budget
#print axioms Tidal.Letter.Sensor.Fits.weighted
#print axioms Tidal.Letter.Sensor.Weighted.exact
#print axioms Tidal.Letter.Five.factor
#print axioms Tidal.Letter.Five.observed
#print axioms Tidal.Alert.allowance_eq
#print axioms Tidal.Alert.Window.certified
#print axioms Tidal.Alert.Window.both
#print axioms Tidal.Alert.full_window
#print axioms Tidal.Letter.Family.Images.values
#print axioms Tidal.Letter.Assembly.Accurate.signals
#print axioms Tidal.Letter.Assembly.Aligned.one_pair
#print axioms Tidal.Particle.Geodesic.redshift
#print axioms Tidal.Guard.transport
#print axioms Tidal.Guard.alter
#print axioms Tidal.Letter.Sensor.fixed_event
#print axioms Tidal.Letter.Sensor.exposed
#print axioms Tidal.Letter.Sensor.Subquadratic.of_limit
#print axioms Tidal.Letter.Sensor.Subquadratic.pow
#print axioms Tidal.Letter.Sensor.Exposed.report
#print axioms Tidal.Letter.Assembly.Aligned.exposed
#print axioms Tidal.Letter.Assembly.Aligned.targets
#print axioms Tidal.Letter.Assembly.Aligned.same_input
#print axioms Tidal.Scale.paired_words
#print axioms Tidal.Scale.contrast
#print axioms Tidal.Scale.Earlier.delay
#print axioms Tidal.Scale.common_step
#print axioms Tidal.Letter.Assembly.Aligned.imitates
#print axioms Tidal.Letter.Assembly.Far.miss
#print axioms Tidal.Letter.Assembly.Aligned.ambiguity
#print axioms Tidal.Guard.cubic_ns
#print axioms Tidal.Guard.Fits.sharp
#print axioms Tidal.Guard.fit_pair
#print axioms Tidal.Guard.Moments.scale
#print axioms Tidal.Guard.Moments.triad
#print axioms Tidal.Guard.transfer_beam
#print axioms Tidal.Letter.Logbook.Zoom.screen
#print axioms Tidal.Letter.Logbook.entire
#print axioms Tidal.Letter.Actual.moments
#print axioms Tidal.Precision.frobenius
#print axioms Tidal.Precision.square
#print axioms Tidal.Precision.pairing
#print axioms Tidal.Precision.product
#print axioms Tidal.Precision.cubic_bound
#print axioms Tidal.Precision.cubic_sub
#print axioms Tidal.Guard.normal
#print axioms Tidal.Guard.mass
#print axioms Tidal.Guard.small_clearance
#print axioms Tidal.Guard.clearance_bound
#print axioms Tidal.Guard.quadratic
#print axioms Tidal.Guard.Moments.response
#print axioms Tidal.Guard.gain_pos
#print axioms Tidal.Guard.pole_bound
#print axioms Tidal.Guard.pole_upper
#print axioms Tidal.Guard.pole_lower
#print axioms Tidal.Guard.Moments.majorant
#print axioms Tidal.Guard.Moments.high
#print axioms Tidal.Letter.Actual.amplification
#print axioms Tidal.Letter.Risk.small
#print axioms Tidal.Letter.Risk.bracket
#print axioms Tidal.Letter.Risk.level_limit
#print axioms Tidal.Letter.Risk.level_top
#print axioms Tidal.Letter.Risk.transfer
#print axioms Tidal.Letter.Marginal.risk
#print axioms Tidal.Letter.Accord.risk
#print axioms Tidal.Letter.Separated.risk
#print axioms Tidal.Guard.indexSensitivity
#print axioms Tidal.Letter.Actual.absoluteFails
#print axioms Tidal.Letter.Logbook.Zoom.quiet
#print axioms Tidal.Letter.Logbook.quiet_band
#print axioms Tidal.Letter.exceptionalDirection
#print axioms Tidal.Letter.Actual.slowArea
#print axioms Tidal.Letter.SlowArea.digits
#print axioms Tidal.Letter.Assembly.Aligned.exceptions
#print axioms Tidal.Letter.Assembly.Aligned.risks
#print axioms Tidal.Cutoff.crest_height
#print axioms Tidal.Cutoff.crest_gain
#print axioms Tidal.Cutoff.late_gauge
#print axioms Tidal.Cutoff.curvature
#print axioms Tidal.Cutoff.passagePosition
#print axioms Tidal.Cutoff.passage_gain
#print axioms Tidal.Contractions.components
#print axioms Tidal.Contractions.measured
#print axioms Tidal.Expansion.matchEigenvalues
#print axioms Tidal.Expansion.measured
#print axioms Tidal.Expansion.moments
#print axioms Tidal.Expansion.notExact
#print axioms Tidal.Expansion.leading
#print axioms Tidal.Expansion.background
#print axioms Tidal.Expansion.noExactSpectrum
#print axioms Tidal.Letter.Population.regular
#print axioms Tidal.Letter.Population.fibre
#print axioms Tidal.Letter.Population.background
#print axioms Tidal.Streak.Burst.slip
#print axioms Tidal.Streak.Law.slip
#print axioms Tidal.Streak.full_fibre
#print axioms Tidal.Streak.shifted
#print axioms Tidal.Letter.Assembly.Aligned.slips
#print axioms Tidal.Echo.fine_neBot
#print axioms Tidal.Scale.stopped
#print axioms Tidal.Deviation.broken
#print axioms Tidal.Deviation.choices
#print axioms Tidal.Deviation.binomial
#print axioms Tidal.Finite.Nearby.reach
#print axioms Tidal.Finite.announce
#print axioms Tidal.Letter.Scan.countAt
#print axioms Tidal.Motion.segment
#print axioms Tidal.Finite.Agrees.measured
#print axioms Tidal.Finite.Prefix.decoded
#print axioms Tidal.Finite.Observed.record
#print axioms Tidal.Finite.Observed.universal
#print axioms Tidal.Letter.Family.segments
#print axioms Tidal.Finite.Agrees.self
#print axioms Tidal.Percentile.top_upper
#print axioms Tidal.Percentile.top_lower
#print axioms Tidal.Percentile.raw_mass
#print axioms Tidal.Percentile.Within.inter
#print axioms Tidal.Percentile.Flat.interval
#print axioms Tidal.Percentile.top_near
#print axioms Tidal.Percentile.bracket
#print axioms Tidal.Percentile.low_range
#print axioms Tidal.Percentile.loss_range
#print axioms Tidal.Percentile.edge_value
#print axioms Tidal.Percentile.bridge
#print axioms Tidal.Percentile.raw_near
#print axioms Tidal.Percentile.fixed_near
#print axioms Tidal.Percentile.bit_score
#print axioms Tidal.Percentile.switched
#print axioms Tidal.Percentile.Flat.split
#print axioms Tidal.Percentile.Fits.split
#print axioms Tidal.Percentile.switch_near
#print axioms Tidal.Letter.Assembly.Aligned.attains
#print axioms Tidal.Percentile.common_relabel
#print axioms Tidal.Percentile.Signal.blind
#print axioms Tidal.Percentile.Signal.report
#print axioms Tidal.Percentile.Blind.error
#print axioms Tidal.Percentile.Blind.fine
#print axioms Tidal.Percentile.Blind.separate
#print axioms Tidal.Letter.Assembly.Aligned.unlabelled
#print axioms Tidal.Percentile.crossing_range
#print axioms Tidal.Percentile.rate_mono
#print axioms Tidal.Percentile.rate_eq
#print axioms Tidal.Percentile.rate_cover
#print axioms Tidal.Percentile.split_rate
#print axioms Tidal.Percentile.balance
#print axioms Tidal.Percentile.Fits.flat
#print axioms Tidal.Percentile.Flat.closed
#print axioms Tidal.Percentile.Flat.strict
#print axioms Tidal.Percentile.Flat.atom
#print axioms Tidal.Percentile.split_count
#print axioms Tidal.Percentile.Signal.nonempty
#print axioms Tidal.Alert.tick_first
#print axioms Tidal.Alert.tick_same
#print axioms Tidal.Alert.recorded
#print axioms Tidal.Alert.digit_clock
#print axioms Tidal.Alert.Clock.bracket
#print axioms Tidal.Alert.ruler
#print axioms Tidal.Alert.Ruler.band
#print axioms Tidal.Letter.Assembly.budgets
#print axioms Tidal.Alert.Band.accurate
#print axioms Tidal.Alert.Band.signals
#print axioms Tidal.Alert.Found.shrink
#print axioms Tidal.Alert.Found.finite
#print axioms Tidal.Alert.accepts_finite
#print axioms Tidal.Alert.Band.impossible
#print axioms Tidal.Alert.Band.search
#print axioms Tidal.Alert.Lead.rate
#print axioms Tidal.Alert.Supply.polynomial
#print axioms Tidal.Alert.Supply.rate
#print axioms Tidal.Alert.Supply.critical
#print axioms Tidal.Alert.tick_le
#print axioms Tidal.Alert.tick_mono
#print axioms Tidal.Budget.charge_meas
#print axioms Tidal.Budget.charge_past
#print axioms Tidal.Budget.discount
#print axioms Tidal.Budget.bad_meas
#print axioms Tidal.Budget.control
#print axioms Tidal.Budget.protect
#print axioms Tidal.Budget.cover
#print axioms Tidal.Budget.Margin.buffer
#print axioms Tidal.Budget.Buffer.start
#print axioms Tidal.Budget.Probes.position
#print axioms Tidal.Budget.schedule
#print axioms Tidal.Budget.Protocol.predict
#print axioms Tidal.Budget.pieces
#print axioms Tidal.Budget.Piece.protocol
#print axioms Tidal.Alert.Window.rounded
#print axioms Tidal.Alert.Window.check
#print axioms Tidal.Letter.Assembly.Aligned.frontier
#print axioms Tidal.Budget.jumps
#print axioms Tidal.Budget.Jumps.intervals
#print axioms Tidal.Budget.Jumps.hidden
#print axioms Tidal.Budget.Hidden.common
#print axioms Tidal.Budget.Hidden.reject
#print axioms Tidal.Alert.Common.impossible
#print axioms Tidal.Budget.power_error
#print axioms Tidal.Budget.small_error
#print axioms Tidal.Rival.width_pos
#print axioms Tidal.Rival.comparable
#print axioms Tidal.Rival.same
#print axioms Tidal.Rival.scaled
#print axioms Tidal.Rival.movement
#print axioms Tidal.Rival.History.of_last
#print axioms Tidal.Rival.History.trans
#print axioms Tidal.Rival.origin
#print axioms Tidal.Rival.early
#print axioms Tidal.Rival.interior
#print axioms Tidal.Rival.late
#print axioms Tidal.Rival.shrinking
#print axioms Tidal.Rival.target
#print axioms Tidal.Rival.contains
#print axioms Tidal.Rival.reaches
#print axioms Tidal.Rival.width_eq
#print axioms Tidal.Rival.gaps
#print axioms Tidal.Rival.cut
#print axioms Tidal.Rival.uniform
#print axioms Tidal.Rival.step
#print axioms Tidal.Rival.pair
#print axioms Tidal.Letter.Assembly.Aligned.splits
#print axioms Tidal.Rival.Pair.collision
#print axioms Tidal.Rival.Pair.close
#print axioms Tidal.Letter.Assembly.Aligned.trials
#print axioms Tidal.Letter.Assembly.Aligned.transcript
#print axioms Tidal.Letter.Assembly.Rivals.miss
#print axioms Tidal.Letter.Assembly.Aligned.minimax
#print axioms Tidal.Guard.Amplifies.maximum
#print axioms Tidal.Guard.Moments.maximum
#print axioms Tidal.Letter.Actual.maximum
#print axioms Tidal.Letter.Risk.Law.relative
#print axioms Tidal.Letter.Assembly.Risks.relative
#print axioms Tidal.Alert.certain.valid
#print axioms Tidal.Alert.endpoints
#print axioms Tidal.Alert.Found.stable
#print axioms Tidal.Grid.enough
#print axioms Tidal.Grid.bounded
#print axioms Tidal.Grid.accuracy
#print axioms Tidal.Grid.rounded
#print axioms Tidal.Budget.Protocol.digital
#print axioms Tidal.Grid.large
#print axioms Tidal.Grid.rate_bound
#print axioms Tidal.Grid.divergent
#print axioms Tidal.Grid.saved
#print axioms Tidal.Grid.jumps
#print axioms Tidal.Grid.fringe
#print axioms Tidal.Grid.decay
#print axioms Tidal.Grid.cost
#print axioms Tidal.Grid.estimate
#print axioms Tidal.Grid.avoids
#print axioms Tidal.Grid.resolution
#print axioms Tidal.Grid.fixed
#print axioms Tidal.Grid.clear
#print axioms Tidal.Grid.Clear.protect
#print axioms Tidal.Grid.Coincide.bound
#print axioms Tidal.Grid.geometric
#print axioms Tidal.Grid.total
#print axioms Tidal.Rival.Collision.total
#print axioms Tidal.Letter.Scan.Transcript.digits
#print axioms Tidal.Grid.rate_mem
#print axioms Tidal.Grid.scale_one
#print axioms Tidal.Grid.scale_pos
#print axioms Tidal.Grid.step
#print axioms Tidal.Grid.thin_mem
#print axioms Tidal.Grid.measurable
#print axioms Tidal.Grid.leading
#print axioms Tidal.Grid.common
#print axioms Tidal.Grid.power
#print axioms Tidal.Grid.critical
#print axioms Tidal.Grid.early
#print axioms Tidal.Budget.tilt_bounds
#print axioms Tidal.Budget.scale
#print axioms Tidal.Budget.price_limit
#print axioms Tidal.Budget.choose_scale
#print axioms Tidal.Budget.pays
#print axioms Tidal.Budget.factor_top
#print axioms Tidal.Budget.bounds
#print axioms Tidal.Budget.warning_top
#print axioms Tidal.Budget.affordable
#print axioms Tidal.Budget.places
#print axioms Tidal.Budget.warning_limit
#print axioms Tidal.Budget.probes
#print axioms Tidal.Budget.few
#print axioms Tidal.Letter.Assembly.Aligned.threshold
#print axioms Tidal.Cluster.positive
#print axioms Tidal.Cluster.cancel
#print axioms Tidal.Cluster.gain
#print axioms Tidal.Cluster.shrink
#print axioms Tidal.Cluster.early
#print axioms Tidal.Cluster.mesh_bound
#print axioms Tidal.Cluster.sum_sq
#print axioms Tidal.Cluster.matchAt
#print axioms Tidal.Cluster.fringe
#print axioms Tidal.Cluster.radius_pos
#print axioms Tidal.Cluster.short
#print axioms Tidal.Cluster.Room.loss
#print axioms Tidal.Cluster.Room.spare
#print axioms Tidal.Cluster.sector_size
#print axioms Tidal.Cluster.nested
#print axioms Tidal.Cluster.contained
#print axioms Tidal.Cluster.label_mem
#print axioms Tidal.Cluster.prefix_mem
#print axioms Tidal.Cluster.covers
#print axioms Tidal.Cluster.cloud_mono
#print axioms Tidal.Cluster.cloud_sub
#print axioms Tidal.Cluster.cloud_finite
#print axioms Tidal.Cluster.cloud_meas
#print axioms Tidal.Cluster.real_bound
#print axioms Tidal.Cluster.decrease
#print axioms Tidal.Cluster.agree
#print axioms Tidal.Cluster.label
#print axioms Tidal.Cluster.advance
#print axioms Tidal.Cluster.Block.copy
#print axioms Tidal.Cluster.Block.extend
#print axioms Tidal.Cluster.close
#print axioms Tidal.Cluster.Block.hits
#print axioms Tidal.Cluster.Room.last
#print axioms Tidal.Cluster.children
#print axioms Tidal.Cluster.Room.log_pos
#print axioms Tidal.Cluster.Room.decrease
#print axioms Tidal.Cluster.log_top
#print axioms Tidal.Cluster.batch_top
#print axioms Tidal.Cluster.batch_ge
#print axioms Tidal.Cluster.lower
#print axioms Tidal.Cluster.upper
#print axioms Tidal.Cluster.target_bounds
#print axioms Tidal.Cluster.room
#print axioms Tidal.Cluster.excludes
#print axioms Tidal.Cluster.recurring
#print axioms Tidal.Cluster.far
#print axioms Tidal.Cluster.decay
#print axioms Tidal.Cluster.extend
#print axioms Tidal.Cluster.visits
#print axioms Tidal.Cluster.mesh_eq
#print axioms Tidal.Cluster.window
#print axioms Tidal.Cluster.Ready.pos
#print axioms Tidal.Cluster.Ready.width
#print axioms Tidal.Cluster.ready
#print axioms Tidal.Cluster.Ready.sample
#print axioms Tidal.Cluster.Ready.price
#print axioms Tidal.Cluster.Ready.resolution
#print axioms Tidal.Cluster.Ready.display
#print axioms Tidal.Cluster.word_room
#print axioms Tidal.Cluster.delayed
#print axioms Tidal.Cluster.alternatives
#print axioms Tidal.Cluster.lanes
#print axioms Tidal.Cluster.Lane.cover
#print axioms Tidal.Cluster.Lane.bounds
#print axioms Tidal.Rival.freeze
#print axioms Tidal.Rival.anchor
#print axioms Tidal.Cluster.restrict
#print axioms Tidal.Cluster.miss
#print axioms Tidal.Cluster.common
#print axioms Tidal.Cluster.same_mesh
#print axioms Tidal.Cluster.Ready.move
#print axioms Tidal.Cluster.Ready.loss
#print axioms Tidal.Cluster.Lane.partners
#print axioms Tidal.Cluster.Lane.amplitude
#print axioms Tidal.Cluster.past
#print axioms Tidal.Cluster.Ready.fits
#print axioms Tidal.Cluster.dates
#print axioms Tidal.Cluster.Hit.motion
#print axioms Tidal.Cluster.Hit.option
#print axioms Tidal.Cluster.range
#print axioms Tidal.Cluster.many
#print axioms Tidal.Scale.cylinder_digits
#print axioms Tidal.Letter.Assembly.Aligned.test_steps
#print axioms Tidal.Letter.Assembly.Aligned.inputs
#print axioms Tidal.Letter.Scan.Transcript.history
#print axioms Tidal.Letter.Assembly.Aligned.candidate
#print axioms Tidal.Letter.Assembly.Aligned.delay
#print axioms Tidal.Letter.Assembly.count_guesses
#print axioms Tidal.Letter.Assembly.Candidate.guesses
#print axioms Tidal.Scale.Local.timing
#print axioms Tidal.Letter.Assembly.Aligned.timings
#print axioms Tidal.Scale.stopped_cell
#print axioms Tidal.Fresh.at_stop
#print axioms Tidal.Fresh.separate
#print axioms Tidal.Fresh.measurable_spell
#print axioms Tidal.Fresh.spell_mass
#print axioms Tidal.Fresh.spell_length
#print axioms Tidal.Scale.Calibrated.hits
#print axioms Tidal.Scale.Calibrated.late_bits
#print axioms Tidal.Letter.Assembly.Aligned.every_split
#print axioms Tidal.Letter.Assembly.Aligned.lag
#print axioms Tidal.Cluster.portion_pos
#print axioms Tidal.Letter.Scan.Transcript.tape
#print axioms Tidal.Letter.Assembly.Candidate.uncertain
#print axioms Tidal.Cluster.frequent_loss
#print axioms Tidal.Letter.Assembly.Delay.lower
#print axioms Tidal.Letter.Assembly.Lag.trim
#print axioms Tidal.Budget.fixed_cost
#print axioms Tidal.Letter.Assembly.advance
#print axioms Tidal.Letter.Assembly.Aligned.upper
#print axioms Tidal.Cluster.cut_bounds
#print axioms Tidal.Cluster.pivots
#print axioms Tidal.Cluster.Pivot.cross
#print axioms Tidal.Cluster.Pivot.order
#print axioms Tidal.Cluster.Hit.common
#print axioms Tidal.Cluster.interval
#print axioms Tidal.Cluster.fork
#print axioms Tidal.Cluster.mesh_zero
#print axioms Tidal.Cluster.mesh_anti
#print axioms Tidal.Letter.Assembly.Aligned.alternative
#print axioms Tidal.Letter.Assembly.Aligned.fork
#print axioms Tidal.Letter.Assembly.Fork.priority
#print axioms Tidal.Budget.corrected
#print axioms Tidal.Budget.ends_cost
#print axioms Tidal.Budget.sparse
#print axioms Tidal.Budget.Protocol.last
#print axioms Tidal.Budget.Piece.scheduled
#print axioms Tidal.Letter.Assembly.Upper.marginal
#print axioms Tidal.Letter.Online.take_signal
#print axioms Tidal.Letter.Online.Timely.ballot
#print axioms Tidal.Letter.Online.reading
#print axioms Tidal.Letter.Online.silent
#print axioms Tidal.Letter.Online.sound
#print axioms Tidal.Letter.Online.solve
#print axioms Tidal.Letter.Assembly.Aligned.solve
#print axioms Tidal.Letter.Assembly.Aligned.feasible
#print axioms Tidal.Letter.Assembly.Aligned.excludes
#print axioms Tidal.Letter.Assembly.Aligned.necessary
#print axioms Tidal.Letter.Assembly.Aligned.bounds
#print axioms Tidal.Letter.Assembly.Aligned.slope
#print axioms Tidal.Letter.Assembly.Slope.percent
#print axioms Tidal.Cluster.Hit.scale
#print axioms Tidal.Cluster.iter_top
#print axioms Tidal.Cluster.logs
#print axioms Tidal.Cluster.fine
#print axioms Tidal.Letter.Online.Timely.replay
#print axioms Tidal.Letter.Online.Timely.guess
#print axioms Tidal.Letter.Assembly.Aligned.surcharge
#print axioms Tidal.Letter.Assembly.Slope.uniform
#print axioms Tidal.Spelling.compare
#print axioms Tidal.Spelling.branch
#print axioms Tidal.Spelling.cloud
#print axioms Tidal.Spelling.three
#print axioms Tidal.Spelling.one
#print axioms Tidal.Spelling.mono
#print axioms Tidal.Spelling.gauss
#print axioms Tidal.Spelling.mass_bounds
#print axioms Tidal.Spelling.positive
#print axioms Tidal.Spelling.ceiling
#print axioms Tidal.Spelling.product
#print axioms Tidal.Spelling.tally_next
#print axioms Tidal.Spelling.tally_add
#print axioms Tidal.Spelling.tally_le
#print axioms Tidal.Spelling.tally_true
#print axioms Tidal.Spelling.tally_eq
#print axioms Tidal.Spelling.stopped
#print axioms Tidal.Spelling.spell_eq
#print axioms Tidal.Spelling.spell_add
#print axioms Tidal.Spelling.below
#print axioms Tidal.Spelling.winner
#print axioms Tidal.Spelling.bounds
#print axioms Tidal.Spelling.peak_pos
#print axioms Tidal.Spelling.peak_le
#print axioms Tidal.Fresh.cons
#print axioms Tidal.Fresh.alike
#print axioms Tidal.Spelling.upper_step
#print axioms Tidal.Spelling.by_ones
#print axioms Tidal.Spelling.alternating_tally
#print axioms Tidal.Spelling.frequent
#print axioms Tidal.Spelling.sharp_bounds
#print axioms Tidal.Spelling.split
#print axioms Tidal.Spelling.peak_add
#print axioms Tidal.Spelling.cost_add
#print axioms Tidal.Spelling.cost_bounds
#print axioms Tidal.Spelling.empty
#print axioms Tidal.Spelling.finite_error
#print axioms Tidal.Spelling.exponential
#print axioms Tidal.Spelling.limit
#print axioms Tidal.Spelling.rate_bounds
#print axioms Tidal.Spelling.rate_pos
#print axioms Tidal.Spelling.robust
#print axioms Tidal.Scale.Calibrated.test
#print axioms Tidal.Spelling.length
#print axioms Tidal.Spelling.occurs
#print axioms Tidal.Spelling.tail
#print axioms Tidal.Letter.Assembly.Precision.tail
#print axioms Tidal.Budget.fee_low
#print axioms Tidal.Budget.bill_le
#print axioms Tidal.Budget.bill_tally
#print axioms Tidal.Budget.common_bill
#print axioms Tidal.Budget.shared_bill
#print axioms Tidal.Budget.levy_pos
#print axioms Tidal.Budget.levy_top
#print axioms Tidal.Budget.Piece.guarded
#print axioms Tidal.Letter.Assembly.frugal
#print axioms Tidal.Letter.Assembly.Aligned.refined
#print axioms Tidal.Letter.Assembly.Aligned.afford
#print axioms Tidal.Cluster.Block.large
#print axioms Tidal.Cluster.Block.ones
#print axioms Tidal.Cluster.step
#print axioms Tidal.Cluster.Lane.center
#print axioms Tidal.Cluster.fan_size
#print axioms Tidal.Cluster.loss_pos
#print axioms Tidal.Letter.Assembly.Slope.estimate
#print axioms Tidal.Cluster.stencil_end
#print axioms Tidal.Cluster.Block.start
#print axioms Tidal.Cluster.Block.split
#print axioms Tidal.Cluster.Block.letter
#print axioms Tidal.Cluster.strip_size
#print axioms Tidal.Cluster.strip_open
#print axioms Tidal.Cluster.matched
#print axioms Tidal.Spelling.observed
#print axioms Tidal.Spelling.measured
#print axioms Tidal.Spelling.comparison
#print axioms Tidal.Spelling.stationary_pos
#print axioms Tidal.Spelling.stationary_rate
#print axioms Tidal.Spelling.recover
#print axioms Tidal.Letter.Assembly.Aligned.readout
#print axioms Tidal.Letter.Assembly.measured_cost
#print axioms Tidal.Spelling.exact_peak
#print axioms Tidal.Spelling.odd_tally
#print axioms Tidal.Spelling.highest
#print axioms Tidal.Alternation.test
#print axioms Tidal.Alternation.marked
#print axioms Tidal.Alternation.pushed
#print axioms Tidal.Alternation.measurable
#print axioms Tidal.Alternation.move
#print axioms Tidal.Alternation.transport
#print axioms Tidal.Alternation.ones
#print axioms Tidal.Alternation.zeros
#print axioms Tidal.Alternation.Below.extend
#print axioms Tidal.Alternation.skip
#print axioms Tidal.Alternation.average
#print axioms Tidal.Alternation.mixture
#print axioms Tidal.Alternation.Below.gauss
#print axioms Tidal.Alternation.squares_sum
#print axioms Tidal.Alternation.bounds
#print axioms Tidal.Alternation.credit_pos
#print axioms Tidal.Alternation.margin
#print axioms Tidal.Alternation.factor
#print axioms Tidal.Alternation.telescope
#print axioms Tidal.Alternation.insert
#print axioms Tidal.Alternation.single
#print axioms Tidal.Alternation.both
#print axioms Tidal.Alternation.prefer
#print axioms Tidal.Alternation.Below.trans
#print axioms Tidal.Alternation.Below.mono
#print axioms Tidal.Alternation.stroke_eq
#print axioms Tidal.Alternation.stroke_meas
#print axioms Tidal.Alternation.first
#print axioms Tidal.Alternation.recurrence
#print axioms Tidal.Alternation.best
#print axioms Tidal.Alternation.optimal
#print axioms Tidal.Alternation.length
#print axioms Tidal.Alternation.trim
#print axioms Tidal.Alternation.maximal
#print axioms Tidal.Alternation.trial_test
#print axioms Tidal.Alternation.image
#print axioms Tidal.Alternation.sandwich
#print axioms Tidal.Alternation.ratio
#print axioms Tidal.Alternation.compare
#print axioms Tidal.Alternation.progress
#print axioms Tidal.Alternation.geometric
#print axioms Tidal.Alternation.exponent
#print axioms Tidal.Alternation.digits
#print axioms Tidal.Alternation.per_decade
#print axioms Tidal.Letter.Assembly.longest_cost
#print axioms Tidal.Alternation.early
#print axioms Tidal.Alternation.passed
#print axioms Tidal.Alternation.cost
#print axioms Tidal.Alternation.late
#print axioms Tidal.Alternation.seen.le
#print axioms Tidal.Alternation.witnessed
#print axioms Tidal.Alternation.at_phase
#print axioms Tidal.Alternation.fast
#print axioms Tidal.Alternation.slow
#print axioms Tidal.Alternation.times
#print axioms Tidal.Alternation.Times.grow
#print axioms Tidal.Alternation.Times.error
#print axioms Tidal.Alternation.Times.measure
#print axioms Tidal.Alternation.typical
#print axioms Tidal.Cluster.orders
#print axioms Tidal.Letter.Assembly.Aligned.binary
#print axioms Tidal.Letter.Assembly.Aligned.bracket
#print axioms Tidal.Letter.Assembly.Binary.rejects
#print axioms Tidal.Letter.Assembly.Bracket.distance
#print axioms Tidal.Letter.Assembly.Aligned.strict
#print axioms Tidal.Cluster.Hit.jumps
#print axioms Tidal.Cluster.Hit.tapes
#print axioms Tidal.Cluster.binary
#print axioms Tidal.Cluster.brackets
#print axioms Tidal.Letter.Online.Counted.early
#print axioms Tidal.Letter.Online.Timely.counted
#print axioms Tidal.Letter.Assembly.Distance.obstruction
#print axioms Tidal.Deadline.flag_eq
#print axioms Tidal.Deadline.preview_eq
#print axioms Tidal.Deadline.cuts_meas
#print axioms Tidal.Deadline.width
#print axioms Tidal.Deadline.safe
#print axioms Tidal.Budget.contract
#print axioms Tidal.Deadline.tail
#print axioms Tidal.Deadline.level_top
#print axioms Tidal.Deadline.cover
#print axioms Tidal.Deadline.pieces
#print axioms Tidal.Budget.debit
#print axioms Tidal.Budget.ruler_range
#print axioms Tidal.Deadline.monotone
#print axioms Tidal.Deadline.flat
#print axioms Tidal.Deadline.protect
#print axioms Tidal.Deadline.table
#print axioms Tidal.Deadline.Margin.clear
#print axioms Tidal.Deadline.Piece.clear
#print axioms Tidal.Deadline.Clear.start
#print axioms Tidal.Deadline.Clear.scan
#print axioms Tidal.Deadline.Clear.digits
#print axioms Tidal.Deadline.Clear.order
#print axioms Tidal.Letter.Online.decide_dates
#print axioms Tidal.Letter.Assembly.Aligned.signals
#print axioms Tidal.Letter.Assembly.Aligned.prepares
#print axioms Tidal.Letter.Assembly.Aligned.identify
#print axioms Tidal.Spelling.reaches
#print axioms Tidal.Spelling.scale_pos
#print axioms Tidal.Spelling.within_exit
#print axioms Tidal.Spelling.tube_bound
#print axioms Tidal.Spelling.same_next
#print axioms Tidal.Spelling.between_bound
#print axioms Tidal.Budget.count_bill
#print axioms Tidal.Budget.pay_until
#print axioms Tidal.Budget.certifies
#print axioms Tidal.Letter.Online.announce
#print axioms Tidal.Letter.Assembly.Lag.allow
#print axioms Tidal.Deadline.Clear.both
#print axioms Tidal.Letter.Assembly.Precision.matched
#print axioms Tidal.Letter.Assembly.Aligned.jointly
#print axioms Tidal.Letter.Assembly.Aligned.joint
#print axioms Tidal.Letter.Assembly.Joint.feasible
#print axioms Tidal.Alternation.compare_prepend
#print axioms Tidal.Alternation.scale
#print axioms Tidal.Alternation.base_score
#print axioms Tidal.Alternation.envelope
#print axioms Tidal.Alternation.prefix_bound
#print axioms Tidal.Alternation.overlap
#print axioms Tidal.Alternation.calibrated
#print axioms Tidal.Spelling.portions
#print axioms Tidal.Cluster.core_size
#print axioms Tidal.Cluster.short_distance
#print axioms Tidal.Cluster.short_fan
#print axioms Tidal.Cluster.shade_open
#print axioms Tidal.Cluster.bands
#print axioms Tidal.Cluster.shade_digit
#print axioms Tidal.Cluster.Band.fan
#print axioms Tidal.Cluster.Block.high
#print axioms Tidal.Cluster.Block.tall
#print axioms Tidal.Cluster.shared_size
#print axioms Tidal.Cluster.near_tail
#print axioms Tidal.Cluster.Band.bounds
#print axioms Tidal.Cluster.Band.amplitude
#print axioms Tidal.Cluster.Band.partners
#print axioms Tidal.Cluster.stage
#print axioms Tidal.Cluster.Hit.record
#print axioms Tidal.Cluster.Band.protected
#print axioms Tidal.Cluster.toggle
#print axioms Tidal.Cluster.Delay.next_bit
#print axioms Tidal.Cluster.double
#print axioms Tidal.Cluster.two
#print axioms Tidal.Letter.Assembly.Aligned.paired
#print axioms Tidal.Letter.Assembly.Paired.exactLoss
#print axioms Tidal.Cluster.bound
#print axioms Tidal.Deadline.cost
#print axioms Tidal.Deadline.at_cut
#print axioms Tidal.Deadline.site_pos
#print axioms Tidal.Deadline.site_count
#print axioms Tidal.Deadline.shrink_pos
#print axioms Tidal.Deadline.shrink_le
#print axioms Tidal.Deadline.shrink_bound
#print axioms Tidal.Deadline.guards_meas
#print axioms Tidal.Deadline.original
#print axioms Tidal.Deadline.guards_width
#print axioms Tidal.Deadline.Includes.bit_eq
#print axioms Tidal.Deadline.Includes.next
#print axioms Tidal.Deadline.Includes.follows
#print axioms Tidal.Deadline.following
#print axioms Tidal.Deadline.surcharge_nonneg
#print axioms Tidal.Deadline.Clear.read
#print axioms Tidal.Deadline.twos
#print axioms Tidal.Deadline.last_one
#print axioms Tidal.Deadline.bill_add
#print axioms Tidal.Deadline.extraFee_pos
#print axioms Tidal.Deadline.letters_eq
#print axioms Tidal.Deadline.pay_to
#print axioms Tidal.Deadline.Includes.branch
#print axioms Tidal.Deadline.Clear.through
#print axioms Tidal.Deadline.Clear.bit_first
#print axioms Tidal.Deadline.Clear.length_first
#print axioms Tidal.Deadline.Clear.terminal
#print axioms Tidal.Letter.Online.waiting
#print axioms Tidal.Letter.Online.timely_pair
#print axioms Tidal.Letter.Online.on_time
#print axioms Tidal.Letter.Assembly.Prompt.success
#print axioms Tidal.Letter.Assembly.Aligned.prompt
#print axioms Tidal.Spelling.density
#print axioms Tidal.Letter.Assembly.Aligned.bands
#print axioms Tidal.Letter.Assembly.Bands.measured
#print axioms Tidal.Bell.reliable
#print axioms Tidal.Bell.Reliable.quiet
#print axioms Tidal.Bell.Reliable.sound
#print axioms Tidal.Bell.timing
#print axioms Tidal.Bell.difference
#print axioms Tidal.Bell.sharpen
#print axioms Tidal.Bell.Ready.rings
#print axioms Tidal.Letter.Assembly.Lag.guide
#print axioms Tidal.Letter.Assembly.Universal.autonomous
#print axioms Tidal.Letter.Assembly.Strikes.images
#print axioms Tidal.Bell.latest
#print axioms Tidal.Bell.extract
#print axioms Tidal.Bell.simulated
#print axioms Tidal.Bell.Exact.simulate
#print axioms Tidal.Bell.Rings.current
#print axioms Tidal.Letter.Assembly.Aligned.punctual
#print axioms Tidal.Letter.Assembly.Aligned.independent
#print axioms Tidal.Letter.Assembly.simulate
#print axioms Tidal.Letter.Assembly.independent_subset
#print axioms Tidal.Letter.Assembly.sixth
#print axioms Tidal.Letter.Assembly.sufficient_count
#print axioms Tidal.Letter.Assembly.Aligned.comparisonBounds
#print axioms Tidal.Letter.Assembly.ComparisonBounds.uniform
#print axioms Tidal.Letter.Assembly.ComparisonBounds.percent
#print axioms Tidal.Letter.Assembly.ComparisonBounds.measured
#print axioms Tidal.Deadline.Clear.report
#print axioms Tidal.Bell.ready
#print axioms Tidal.Bell.Ready.mono
#print axioms Tidal.Alert.through.symm
#print axioms Tidal.Alert.through.trans
#print axioms Tidal.Alert.through.between
#print axioms Tidal.Alert.terminal_iff
#print axioms Tidal.Alert.certain.terminal
#print axioms Tidal.Alert.terminal.before
#print axioms Tidal.Alert.terminal.finite
#print axioms Tidal.Alert.terminal.of_bound
#print axioms Tidal.Alert.Found.resolved
#print axioms Tidal.Alert.stable_bit
#print axioms Tidal.Alert.resolved.stable
#print axioms Tidal.Alert.resolved.prove
#print axioms Tidal.Alert.bounded
#print axioms Tidal.Alert.accepts.confirmed
#print axioms Tidal.Alert.report_eq
#print axioms Tidal.Alert.certified
#print axioms Tidal.Alert.offset
#print axioms Tidal.Alert.split.shift
#print axioms Tidal.Alert.split.lift
#print axioms Tidal.Alert.true_dates
#print axioms Tidal.Alert.matching
#print axioms Tidal.Alert.exact_report
#print axioms Tidal.Alert.answer
#print axioms Tidal.Bell.later
#print axioms Tidal.Bell.price_le
#print axioms Tidal.Bell.dominates
#print axioms Tidal.Letter.Assembly.supply
#print axioms Tidal.Letter.Assembly.Lag.offers
#print axioms Tidal.Letter.Assembly.Supplied.mono
#print axioms Tidal.Letter.Assembly.Supplied.images
#print axioms Tidal.Letter.Assembly.Lag.vanish
#print axioms Tidal.Letter.Assembly.Lag.advance
#print axioms Tidal.Bell.Reliable.scan
#print axioms Tidal.Bell.Ready.timely
#print axioms Tidal.Letter.Assembly.Supplied.timely
#print axioms Tidal.Letter.Assembly.Lag.diverging
#print axioms Tidal.Letter.Assembly.Lag.universal
#print axioms Tidal.Grid.boundary
#print axioms Tidal.Bell.off_grid
#print axioms Tidal.Bell.before
#print axioms Tidal.Bell.accurate
#print axioms Tidal.Bell.freeze
#print axioms Tidal.Bell.Locked.same
#print axioms Tidal.Bell.menu
#print axioms Tidal.Bell.tracked
#print axioms Tidal.Bell.Tracked.view
#print axioms Tidal.Bell.Tracked.pair
#print axioms Tidal.Bell.Locked.bound
#print axioms Tidal.Bell.Locked.late
#print axioms Tidal.Bell.increasing
#print axioms Tidal.Bell.buys
#print axioms Tidal.Bell.simulate_first
#print axioms Tidal.Letter.Assembly.Punctual.unscheduled
#print axioms Tidal.Letter.Assembly.to_blind
#print axioms Tidal.Letter.Assembly.Simulates.success
#print axioms Tidal.Letter.Assembly.Aligned.replay
#print axioms Tidal.Letter.Assembly.Replay.subset
#print axioms Tidal.Letter.Assembly.ExactLoss.calibrated
#print axioms Tidal.Letter.Assembly.Replay.loss
#print axioms Tidal.Letter.Assembly.Replay.unavoidable
#print axioms Tidal.Letter.Assembly.Loss.mono
#print axioms Tidal.Letter.Assembly.Unavoidable.measured
#print axioms Tidal.Letter.Assembly.Unavoidable.bounded
#print axioms Tidal.Letter.Assembly.outside
#print axioms Tidal.Letter.Assembly.Delay.shortlist
#print axioms Tidal.Bell.finite_shown
#print axioms Tidal.Bell.prefix_data
#print axioms Tidal.Bell.Tracked.agree
#print axioms Tidal.Bell.Locked.film
#print axioms Tidal.Bell.Locked.recover
#print axioms Tidal.Letter.Assembly.Aligned.playback
#print axioms Tidal.Letter.Assembly.Aligned.memory
#print axioms Tidal.Letter.Online.Timely.heard
#print axioms Tidal.Letter.Assembly.consult_exact
#print axioms Tidal.Letter.Assembly.MemoryLimit.causal
#print axioms Tidal.Letter.Assembly.Aligned.chime
#print axioms Tidal.Letter.Assembly.Aligned.automatic
#print axioms Tidal.Bell.datum_cont
#print axioms Tidal.Bell.seed_cont
#print axioms Tidal.Bell.at_time
#print axioms Tidal.Bell.Beam.angle_cont
#print axioms Tidal.Bell.Beam.nearby
#print axioms Tidal.Bell.Beam.reach
#print axioms Tidal.Bell.Beam.angle_lim
#print axioms Tidal.Bell.occurs
#print axioms Tidal.Bell.timings
#print axioms Tidal.Bell.Beam.trace_cont
#print axioms Tidal.Bell.Beam.measurable_bit
#print axioms Tidal.Bell.Beam.decoder
#print axioms Tidal.Bell.Beam.measurable_reading
#print axioms Tidal.Bell.repeated
#print axioms Tidal.Bell.Beam.captions_meas
#print axioms Tidal.Bell.Beam.initial
#print axioms Tidal.Letter.Assembly.opening_eq
#print axioms Tidal.Letter.Assembly.Aligned.still
#print axioms Tidal.Letter.Assembly.ExactLoss.forced
#print axioms Tidal.Letter.Assembly.Obstruction.forced
#print axioms Tidal.Letter.Assembly.rerun_eq
#print axioms Tidal.Letter.Assembly.played_eq
#print axioms Tidal.Letter.Assembly.defer
#print axioms Tidal.Letter.Assembly.rewind_timely
#print axioms Tidal.Letter.Assembly.restart_le
#print axioms Tidal.Letter.Assembly.Aligned.chosen
#print axioms Tidal.Letter.Assembly.Aligned.fixedLoss
#print axioms Tidal.Letter.Assembly.FixedLoss.mono
#print axioms Tidal.Letter.Assembly.Aligned.recorded
#print axioms Tidal.Letter.Assembly.Recorded.measured
#print axioms Tidal.Letter.Assembly.to_archive
#print axioms Tidal.Letter.Assembly.disclose
#print axioms Tidal.Letter.Assembly.FixedLoss.bound
#print axioms Tidal.Letter.Assembly.Recorded.strict
#print axioms Tidal.Letter.Assembly.Aligned.storage
#print axioms Tidal.Letter.Assembly.Storage.uniform
#print axioms Tidal.Letter.Assembly.Storage.percent
#print axioms Tidal.Letter.Assembly.Storage.measured
#print axioms Tidal.Letter.Assembly.fourth
#print axioms Tidal.Letter.Assembly.lower_charge
#print axioms Tidal.Bell.steady_meas
#print axioms Tidal.Bell.unchanged
#print axioms Tidal.Bell.avoid
#print axioms Tidal.Bell.fine_grid
#print axioms Tidal.Bell.sheltered_meas
#print axioms Tidal.Bell.eventually_sheltered
#print axioms Tidal.Bell.lock
#print axioms Tidal.Bell.crisp_meas
#print axioms Tidal.Bell.eventually_crisp
#print axioms Tidal.Bell.faithful
#print axioms Tidal.Letter.Assembly.Aligned.digital
#print axioms Tidal.Letter.Assembly.AccurateDisplays.images
#print axioms Tidal.Letter.Assembly.Digital.images
#print axioms Tidal.Bell.Tracked.ideal
#print axioms Tidal.Letter.Assembly.Digital.canonical
#print axioms Tidal.Letter.Assembly.budget_cap
#print axioms Tidal.Bell.refine_cells
#print axioms Tidal.Bell.learnt
#print axioms Tidal.Letter.Assembly.Aligned.recognize
#print axioms Tidal.Letter.Assembly.restart_top
#print axioms Tidal.Letter.Assembly.Aligned.simulation
#print axioms Tidal.Letter.Assembly.keeps_bound
#print axioms Tidal.Letter.Assembly.at_pair
#print axioms Tidal.Letter.Assembly.Simulation.subset
#print axioms Tidal.Bell.affordable
#print axioms Tidal.Bell.fine
#print axioms Tidal.Bell.reconstruct_eq
#print axioms Tidal.Letter.Assembly.buffered_timely
#print axioms Tidal.Letter.Assembly.Aligned.emulation
#print axioms Tidal.Letter.Assembly.Emulation.subset
#print axioms Tidal.Letter.Assembly.Aligned.equivalent
#print axioms Tidal.Letter.Assembly.Equivalent.cost
#print axioms Tidal.Letter.Assembly.Equivalent.error
#print axioms Tidal.Alternation.cut_range
#print axioms Tidal.Alternation.normalized
#print axioms Tidal.Alternation.relative
#print axioms Tidal.Scale.Calibrated.secant
#print axioms Tidal.Scale.Calibrated.nearby
#print axioms Tidal.Cluster.span_bounds
#print axioms Tidal.Letter.Assembly.Aligned.improves
#print axioms Tidal.Letter.Assembly.Aligned.allowance
#print axioms Tidal.Letter.Assembly.Aligned.percent_allowance
#print axioms Tidal.Letter.Assembly.Allowance.later
#print axioms Tidal.Letter.Assembly.Allowance.same_lead
#print axioms Tidal.Letter.Assembly.Allowance.from_pair
#print axioms Tidal.Spelling.threshold
#print axioms Tidal.Spelling.first_peak
#print axioms Tidal.Spelling.second_peak
#print axioms Tidal.Spelling.next_peak
#print axioms Tidal.Spelling.strip_size
#print axioms Tidal.Spelling.window_size
#print axioms Tidal.Spelling.prepend_one
#print axioms Tidal.Spelling.leading_zero
#print axioms Tidal.Spelling.strip_bound
#print axioms Tidal.Spelling.clipped
#print axioms Tidal.Spelling.after_one
#print axioms Tidal.Spelling.top_edge
#print axioms Tidal.Spelling.bottom_edge
#print axioms Tidal.Spelling.middle_edge
#print axioms Tidal.Spelling.headroom
#print axioms Tidal.Spelling.single_area
#print axioms Tidal.Spelling.head_tail
#print axioms Tidal.Spelling.first_true
#print axioms Tidal.Spelling.first_false
#print axioms Tidal.Spelling.entry_digit
#print axioms Tidal.Spelling.first_branch
#print axioms Tidal.Spelling.double_zero
#print axioms Tidal.Spelling.bound_branch
#print axioms Tidal.Letter.Assembly.Precision.small
#print axioms Tidal.Scale.Calibrated.secants
#print axioms Tidal.Budget.fee_range
#print axioms Tidal.Budget.fee_bounded
#print axioms Tidal.Spelling.reciprocal_gap
#print axioms Tidal.Deadline.overhead_nonneg
#print axioms Tidal.Spelling.room_range
#print axioms Tidal.Spelling.Prior.distance
#print axioms Tidal.Spelling.Prior.bounded
#print axioms Tidal.Spelling.Prior.tall
#print axioms Tidal.Spelling.allowance
#print axioms Tidal.Letter.Assembly.one_more
#print axioms Tidal.Spelling.past_range
#print axioms Tidal.Spelling.coordinate
#print axioms Tidal.Spelling.pull
#print axioms Tidal.Spelling.fixed
#print axioms Tidal.Spelling.strip_rate
#print axioms Tidal.Spelling.pooled
#print axioms Tidal.Spelling.Witness.info
#print axioms Tidal.Spelling.witness_depth
#print axioms Tidal.Spelling.separated
#print axioms Tidal.Spelling.packet_bound
#print axioms Tidal.Letter.Assembly.ExactPrice.costs
#print axioms Tidal.Letter.Assembly.Aligned.steps
#print axioms Tidal.Letter.Assembly.Steps.interval
#print axioms Tidal.Letter.Assembly.Steps.fifth
#print axioms Tidal.Letter.Assembly.crossing
#print axioms Tidal.Budget.common_bill_to
#print axioms Tidal.Guess.missing_finite
#print axioms Tidal.Guess.quiet
#print axioms Tidal.Guess.certain_dates
#print axioms Tidal.Guess.next_date
#print axioms Tidal.Guess.rings
#print axioms Tidal.Spelling.slice_size
#print axioms Tidal.Guess.next_area
#print axioms Tidal.Guess.cell_meas
#print axioms Tidal.Guess.place_dist
#print axioms Tidal.Guess.place_eq
#print axioms Tidal.Guess.portion
#print axioms Tidal.Spelling.phase_bound
#print axioms Tidal.Spelling.chart_bound
#print axioms Tidal.Guess.as_cell
#print axioms Tidal.Guess.portion_sum
#print axioms Tidal.Guess.short_bound
#print axioms Tidal.Letter.Assembly.Precision.shorter
#print axioms Tidal.Letter.Assembly.Lag.guessing
#print axioms Tidal.Letter.Assembly.Aligned.use_current
#print axioms Tidal.Letter.Assembly.Aligned.guess
#print axioms Tidal.Letter.Assembly.fifth_bound
#print axioms Tidal.Letter.Assembly.Steps.percent
#print axioms Tidal.Alternation.fraction
#print axioms Tidal.Alternation.unit_action
#print axioms Tidal.Alternation.action_int
#print axioms Tidal.Spelling.charged
#print axioms Tidal.Alternation.score_zero
#print axioms Tidal.Alternation.calibrated_succ
#print axioms Tidal.Spelling.next_frequency
#print axioms Tidal.Spelling.Covers.same
#print axioms Tidal.Spelling.Covers.above
#print axioms Tidal.Spelling.Covers.below
#print axioms Tidal.Spelling.certified
#print axioms Tidal.Spelling.counted
#print axioms Tidal.Letter.Assembly.cutoff_bounds
#print axioms Tidal.Guess.inside
#print axioms Tidal.Guess.completion_sub
#print axioms Tidal.Guess.covers
#print axioms Tidal.Guess.extra
#print axioms Tidal.Letter.Assembly.charge_bounds
#print axioms Tidal.Letter.Assembly.next_band
#print axioms Tidal.Letter.Assembly.Steps.exponential
#print axioms Tidal.Letter.Assembly.Steps.frequency
#print axioms Tidal.Letter.Assembly.Steps.measured
#print axioms Tidal.Letter.Assembly.Aligned.local_risk
#print axioms Tidal.Letter.Assembly.Aligned.measured
#print axioms Tidal.Spelling.reduced
#print axioms Tidal.Spelling.ordinary
#print axioms Tidal.Guess.same_side
#print axioms Tidal.Guess.one_room
#print axioms Tidal.Letter.Assembly.discount
#print axioms Tidal.Letter.Assembly.level_le
#print axioms Tidal.Letter.Assembly.level_pos
#print axioms Tidal.Letter.Assembly.adjacent
#print axioms Tidal.Letter.Assembly.level_required
#print axioms Tidal.Letter.Assembly.level_enough
#print axioms Tidal.Letter.Assembly.level_remainder
#print axioms Tidal.Letter.Assembly.instruments
#print axioms Tidal.Letter.Assembly.Steps.levels
#print axioms Tidal.Letter.Assembly.Steps.cost_range
#print axioms Tidal.Letter.Assembly.Steps.price_eq
#print axioms Tidal.Cluster.marked_visits
#print axioms Tidal.Cluster.shared_steps
#print axioms Tidal.Scale.Similar.subset
#print axioms Tidal.Scale.Calibrated.similar
#print axioms Tidal.Warning.choices
#print axioms Tidal.Warning.dates
#print axioms Tidal.Warning.separate
#print axioms Tidal.Warning.stage
#print axioms Tidal.Warning.triple
#print axioms Tidal.Warning.safe_size
#print axioms Tidal.Warning.flat_fan
#print axioms Tidal.Warning.share_limit
#print axioms Tidal.Warning.partner_size
#print axioms Tidal.Warning.lower
#print axioms Tidal.Warning.count
#print axioms Tidal.Warning.frequent
#print axioms Tidal.Letter.Assembly.Aligned.tripleLoss
#print axioms Tidal.Letter.Assembly.TripleLoss.forced
#print axioms Tidal.Letter.Assembly.Forced.excludes
#print axioms Tidal.Letter.Assembly.Aligned.lower_price
#print axioms Tidal.Balance.transfer
#print axioms Tidal.Balance.shares
#print axioms Tidal.Balance.quota_eq
#print axioms Tidal.Balance.equalize
#print axioms Tidal.Balance.correct
#print axioms Tidal.Balance.extremal
#print axioms Tidal.Balance.value_max
#print axioms Tidal.Balance.zone_law
#print axioms Tidal.Balance.error_eq
#print axioms Tidal.Balance.pool_loss
#print axioms Tidal.Balance.shaped
#print axioms Tidal.Balance.dispersed
#print axioms Tidal.Balance.Side.bound
#print axioms Tidal.Balance.Bundle.allow
#print axioms Tidal.Balance.price_range
#print axioms Tidal.Balance.price_step
#print axioms Tidal.Balance.decrease
#print axioms Tidal.Balance.Shape.density
#print axioms Tidal.Balance.cap_pair
#print axioms Tidal.Balance.pooled
#print axioms Tidal.Balance.included
#print axioms Tidal.Balance.main_cover
#print axioms Tidal.Balance.extra_cover
#print axioms Tidal.Spelling.groups
#print axioms Tidal.Spelling.fixed_rate
#print axioms Tidal.Balance.short_rate
#print axioms Tidal.Balance.tall_rate
#print axioms Tidal.Balance.merged
#print axioms Tidal.Balance.phase_rate
#print axioms Tidal.Balance.exceptional
#print axioms Tidal.Deadline.bonus_top
#print axioms Tidal.Deadline.Clear.guide
#print axioms Tidal.Deadline.pay_with
#print axioms Tidal.Deadline.Clear.report_with
#print axioms Tidal.Balance.need_forecast
#print axioms Tidal.Balance.tests_stable
#print axioms Tidal.Balance.robust
#print axioms Tidal.Balance.tail_bound
#print axioms Tidal.Balance.read_pair
#print axioms Tidal.Balance.predict_eq
#print axioms Tidal.Balance.exact_date
#print axioms Tidal.Balance.rings
#print axioms Tidal.Balance.allowance_small
#print axioms Tidal.Balance.enough_late
#print axioms Tidal.Balance.total
#print axioms Tidal.Balance.spatial
#print axioms Tidal.Letter.Assembly.Lag.allowFor
#print axioms Tidal.Letter.Assembly.Lag.optimal
#print axioms Tidal.Letter.Assembly.Aligned.attain
#print axioms Tidal.Balance.critical_pos
#print axioms Tidal.Balance.decreasing
#print axioms Tidal.Balance.critical_zero
#print axioms Tidal.Balance.index_le
#print axioms Tidal.Balance.index_pos
#print axioms Tidal.Balance.index_eq
#print axioms Tidal.Balance.at_critical
#print axioms Tidal.Letter.Assembly.Equivalent.exactPrice
#print axioms Tidal.Letter.Assembly.Aligned.forecastLaw
#print axioms Tidal.Letter.Assembly.ForecastLaw.step
#print axioms Tidal.Letter.Assembly.ForecastLaw.critical
#print axioms Tidal.Letter.Assembly.ForecastLaw.minimum
#print axioms Tidal.Balance.selection
#print axioms Tidal.Balance.after_bounds
#print axioms Tidal.Balance.conditional
#print axioms Tidal.Balance.zones
#print axioms Tidal.Balance.signature_price
#print axioms Tidal.Balance.empirical
#print axioms Tidal.Balance.measured
#print axioms Tidal.Letter.Assembly.Aligned.measuredError
#print axioms Tidal.Balance.double_gain
#print axioms Tidal.Letter.Assembly.ForecastLaw.gain
#print axioms Tidal.Letter.Assembly.Forced.calibrated
#print axioms Tidal.Letter.Assembly.Forced.replay
#print axioms Tidal.Letter.Assembly.Aligned.sharpLoss
#print axioms Tidal.Letter.Assembly.error_scale
#print axioms Tidal.Letter.Assembly.index_remainder
#print axioms Tidal.Letter.Assembly.ForecastLaw.remainder
#print axioms Tidal.Letter.Assembly.ForecastLaw.percent
#print axioms Tidal.Letter.Assembly.ForecastLaw.least
#print axioms Tidal.Letter.Assembly.Aligned.measuredMinimum
#print axioms Tidal.Letter.Assembly.Aligned.attainedDensity
#print axioms Tidal.Letter.Assembly.Aligned.observedPrice
#print axioms Tidal.Letter.Assembly.ForecastLaw.prices
#print axioms Tidal.Balance.cut_load
#print axioms Tidal.Balance.off
#print axioms Tidal.Balance.quota_least
#print axioms Tidal.Disk.Clock.substitute
#print axioms Tidal.Disk.Clock.integrate_cost
#print axioms Tidal.Disk.Clock.integrate_slopeCost
#print axioms Tidal.Disk.cauchy
#print axioms Tidal.Disk.cauchy_lip
#print axioms Tidal.Disk.uniform_holo
#print axioms Tidal.Disk.continuous_fderiv
#print axioms Tidal.Disk.variation
#print axioms Tidal.Disk.Source.gradient
#print axioms Tidal.Disk.Source.derivative
#print axioms Tidal.Disk.Source.estimate
#print axioms Tidal.Disk.Source.regular
#print axioms Tidal.Disk.Evolution.contraction
#print axioms Tidal.Disk.Contraction.remainder
#print axioms Tidal.Disk.Evolution.small
#print axioms Tidal.Disk.Evolution.integral_eq
#print axioms Tidal.Disk.Evolution.tail_estimate
#print axioms Tidal.Disk.Diagonal.flow
#print axioms Tidal.Disk.Evolution.derivative
#print axioms Tidal.Disk.Evolution.real_solution
#print axioms Tidal.Disk.Evolution.gradient_estimate
#print axioms Tidal.Disk.backward
#print axioms Tidal.Disk.matrix_bound
#print axioms Tidal.Disk.backward_entries
#print axioms Tidal.Jets.Pass.stable
#print axioms Tidal.Jets.Pass.preserves
#print axioms Tidal.Jets.Approx.matching
#print axioms Tidal.Jets.complete
#print axioms Tidal.Jets.differentiate_primitive
#print axioms Tidal.Jets.prescription
#print axioms Tidal.Jets.taylor_spec
#print axioms Tidal.Jets.prescribe_real
#print axioms Tidal.Bounds.Tame.variation
#print axioms Tidal.Bounds.Tame.apart
#print axioms Tidal.Bounds.Tame.derivative
#print axioms Tidal.Bounds.Tame.primitive
#print axioms Tidal.Bounds.controlled_prescription
#print axioms Tidal.Bounds.Tame.subexp
#print axioms Tidal.Bounds.polynomial_family
#print axioms Tidal.Bounds.Rapid.gradient
#print axioms Tidal.Bounds.Rapid.iterate
#print axioms Tidal.Bounds.correct_ball
#print axioms Tidal.Bounds.Rapid.correct
#print axioms Tidal.Bounds.match_jet
#print axioms Tidal.Jets.line_at
#print axioms Tidal.Jets.line_real_jets
#print axioms Tidal.Bounds.exact_parameters
#print axioms Tidal.Bounds.exact_jets
#print axioms Tidal.Bounds.Tame.real_bounds
#print axioms Tidal.Strip.LinearJet.evaluate
#print axioms Tidal.Strip.solve_unit
#print axioms Tidal.Strip.restore_diff
#print axioms Tidal.Strip.Coefficients.solve
#print axioms Tidal.Strip.envelope
#print axioms Tidal.Strip.System.coefficients
#print axioms Tidal.Strip.System.solve
#print axioms Tidal.Strip.Family.rapid
#print axioms Tidal.Strip.Regular.spatial
#print axioms Tidal.Strip.Fast.iterate
#print axioms Tidal.Strip.Fast.at_time
#print axioms Tidal.Singular.Free.affine
#print axioms Tidal.Singular.Prepared.forcing
#print axioms Tidal.Singular.Margins.clearance
#print axioms Tidal.Singular.Margins.prepared
#print axioms Tidal.Singular.Margins.system
#print axioms Tidal.Singular.Margins.solve
#print axioms Tidal.Strip.mixed
#print axioms Tidal.Strip.Time.spatial
#print axioms Tidal.Strip.Time.vanish
#print axioms Tidal.LocalWave.cancel
#print axioms Tidal.LocalWave.Flow.momentum
#print axioms Tidal.LocalWave.Flow.exact_of_slice
#print axioms Tidal.LocalWave.Flow.exact_of_decay
#print axioms Tidal.Singular.Free.physical
#print axioms Tidal.Singular.Weighted.accurate
#print axioms Tidal.Singular.Weighted.slope_error
#print axioms Tidal.Singular.Weighted.derivatives
#print axioms Tidal.Singular.Weighted.flow
#print axioms Tidal.Strip.derivative_extend
#print axioms Tidal.Singular.Central.balanced
#print axioms Tidal.Singular.Central.margins
#print axioms Tidal.Singular.Weighted.scaled_small
#print axioms Tidal.Singular.Weighted.exact
#print axioms Tidal.Strip.Fast.primitive
#print axioms Tidal.LocalWave.Flow.potential_at_infinity
#print axioms Tidal.Singular.Weighted.inverse
#print axioms Tidal.Singular.terminal
#print axioms Tidal.Singular.Terminal.initial
#print axioms Tidal.Singular.Terminal.derivatives
#print axioms Tidal.Singular.adjusted_terminal
#print axioms Tidal.Strip.Variation.mul
#print axioms Tidal.Strip.Variation.exp
#print axioms Tidal.Leg.align
#print axioms Tidal.Leg.affine
#print axioms Tidal.Leg.Frame.acc_var
#print axioms Tidal.Leg.Frame.forcing
#print axioms Tidal.Leg.Frame.solve
#print axioms Tidal.Leg.speed_rate
#print axioms Tidal.Leg.Correction.rebuildT
#print axioms Tidal.Leg.Correction.flow
#print axioms Tidal.Leg.change_rhs
#print axioms Tidal.Leg.Flow.physical
#print axioms Tidal.Strip.Window.amplify
#print axioms Tidal.Leg.Comparison.frame
#print axioms Tidal.Leg.Comparison.prepare
#print axioms Tidal.Leg.Comparison.produce
#print axioms Tidal.LocalWave.Exact.valid
#print axioms Tidal.Leg.Comparison.transport
#print axioms Tidal.Leg.Passage.slice
#print axioms Tidal.Leg.Passage.derivatives
#print axioms Tidal.Strip.Window.primitive
#print axioms Tidal.LocalWave.Flow.potential
#print axioms Tidal.Strip.Datum.logAbs
#print axioms Tidal.Strip.logAbs_small
#print axioms Tidal.Soliton.Thin.roof_right
#print axioms Tidal.Soliton.Thin.tilt_right
#print axioms Tidal.Soliton.Thin.identity
#print axioms Tidal.Soliton.Good.energy
#print axioms Tidal.Soliton.Good.orbit
#print axioms Tidal.Soliton.Good.comparison
#print axioms Tidal.Soliton.Good.asymptote
#print axioms Tidal.Soliton.Parameters.next_height
#print axioms Tidal.Soliton.Parameters.next_twist
#print axioms Tidal.Soliton.Parameters.exchange
#print axioms Tidal.Soliton.Reflection.backward
#print axioms Tidal.Track.Inside.next
#print axioms Tidal.Track.Timing.inside
#print axioms Tidal.Track.One.bound
#print axioms Tidal.Track.Aligned.step
#print axioms Tidal.Track.Aligned.reflection
#print axioms Tidal.Track.Start.aligned
#print axioms Tidal.Track.Start.central
#print axioms Tidal.Track.shift_center
#print axioms Tidal.Track.initial_trace
#print axioms Tidal.Track.Start.final_trace
#print axioms Tidal.Track.Start.terminal_match
#print axioms Tidal.Track.Start.retreat
#print axioms Tidal.Strip.glue_regular_at
#print axioms Tidal.Strip.Cut.time
#print axioms Tidal.LocalWave.Model.join
#print axioms Tidal.LocalWave.Continuation.prolong
#print axioms Tidal.Track.Start.stages
#print axioms Tidal.Track.Start.global
#print axioms Tidal.Realize.Input.start
#print axioms Tidal.Realize.Input.jet
#print axioms Tidal.Strip.Accurate.exponential
#print axioms Tidal.Realize.Input.small_error
#print axioms Tidal.Realize.Input.solve
#print axioms Tidal.Realize.Solved.bounds
#print axioms Tidal.Singular.Weighted.blue
#print axioms Tidal.LocalWave.Model.real_solution
#print axioms Tidal.LocalWave.Wave.travel
#print axioms Tidal.Realize.Solved.prescribed
#print axioms Tidal.Realize.Solved.local_model
#print axioms Tidal.Singular.scaled_derivative
#print axioms Tidal.Singular.Terminal.gradients
#print axioms Tidal.LocalWave.physical_limit
#print axioms Tidal.Endpoint.actual
#print axioms Tidal.Endpoint.exponents_eq
#print axioms Tidal.Endpoint.diagonal_eq
#print axioms Tidal.Endpoint.Settles.nonflat
#print axioms Tidal.Realize.Solved.close
#print axioms Tidal.Realize.Solved.result
#print axioms Tidal.Realize.prescription
#print axioms Tidal.Smooth.joint
#print axioms Tidal.Smooth.Level.spatial
#print axioms Tidal.Smooth.Series.smooth
#print axioms Tidal.Smooth.Cylinder.analytic
#print axioms Tidal.Smooth.Cylinder.connection
#print axioms Tidal.Realize.smooth_prescription
#print axioms Tidal.Takeoff.Contact.lower
#print axioms Tidal.Takeoff.Active.passes
#print axioms Tidal.Takeoff.Active.forward_value
#print axioms Tidal.Takeoff.Ready.input
#print axioms Tidal.Takeoff.Ready.apply
#print axioms Tidal.Takeoff.tangent_smooth
#print axioms Tidal.Takeoff.iter_row
#print axioms Tidal.Takeoff.family_smooth
#print axioms Tidal.Takeoff.Pair.step
#print axioms Tidal.Takeoff.pairs
#print axioms Tidal.Takeoff.face_ne
#print axioms Tidal.Takeoff.normalized
#print axioms Tidal.Takeoff.circle_eq
#print axioms Tidal.Takeoff.Arc.jets
#print axioms Tidal.Takeoff.Arc.slopes
#print axioms Tidal.Takeoff.Slice.ready
#print axioms Tidal.Takeoff.Slice.target
#print axioms Tidal.Takeoff.Departure.select
#print axioms Tidal.Landing.work
#print axioms Tidal.Landing.OnLeg.upper
#print axioms Tidal.Landing.cuts
#print axioms Tidal.Landing.Cuts.suppression
#print axioms Tidal.Landing.Series.return_energy
#print axioms Tidal.Landing.Series.find
#print axioms Tidal.Landing.Series.density
#print axioms Tidal.Landing.Series.ratio
#print axioms Tidal.Landing.Series.depth
#print axioms Tidal.Landing.sample
#print axioms Tidal.Landing.entrance
#print axioms Tidal.Landing.Original.chain
#print axioms Tidal.Landing.visits
#print axioms Tidal.Landing.choose
#print axioms Tidal.Landing.Chosen.uniform
#print axioms Tidal.Landing.prescribe
#print axioms Tidal.Landing.previous
#print axioms Tidal.Landing.Series.energy
#print axioms Tidal.Landing.Series.decay
#print axioms Tidal.Landing.Chosen.tracking
#print axioms Tidal.Collar.Piece.Match.full
#print axioms Tidal.Collar.trace_valid
#print axioms Tidal.Collar.base_valid
#print axioms Tidal.Collar.model_jets
#print axioms Tidal.Collar.Piece.join_valid
#print axioms Tidal.Collar.Piece.core
#print axioms Tidal.Collar.Piece.exterior
#print axioms Tidal.Weighted.jet_mul
#print axioms Tidal.Weighted.Control.mul
#print axioms Tidal.Weighted.taylor
#print axioms Tidal.Weighted.contact
#print axioms Tidal.Collar.Sized.inv
#print axioms Tidal.Collar.Apart.keep
#print axioms Tidal.Collar.Close.div
#print axioms Tidal.Collar.blend_close
#print axioms Tidal.Collar.rescale
#print axioms Tidal.Collar.Ordinary.primitive
#print axioms Tidal.Collar.Compatible.change_F
#print axioms Tidal.Collar.Compatible.change_M
#print axioms Tidal.Collar.exp_change
#print axioms Tidal.Collar.log_change
#print axioms Tidal.Collar.Matching.rates
#print axioms Tidal.Collar.Matching.cost
#print axioms Tidal.Collar.Matching.patch
#print axioms Tidal.Collar.unweight
#print axioms Tidal.Collar.full_slice
#print axioms Tidal.Collar.Region.data
#print axioms Tidal.Collar.Region.apart
#print axioms Tidal.Collar.Region.gap
#print axioms Tidal.Collar.Region.jets
#print axioms Tidal.Collar.Region.matching
#print axioms Tidal.Collar.Region.join
#print axioms Tidal.Collar.place
#print axioms Tidal.Collar.per_width
#print axioms Tidal.Collar.Grid.exterior
#print axioms Tidal.Collar.Grid.loop
#print axioms Tidal.Collar.Fitted.whole
#print axioms Tidal.Collar.Fitted.model
#print axioms Tidal.Tiling.Mesh.periodic
#print axioms Tidal.Tiling.Mesh.collars
#print axioms Tidal.Tiling.extra
#print axioms Tidal.Tiling.Pattern.replace
#print axioms Tidal.Tiling.construct
#print axioms Tidal.Tiling.actual
#print axioms Tidal.Tiling.prescribe
#print axioms Tidal.Collar.integrate
#print axioms Tidal.Collar.Piece.Valid.paired_deriv
#print axioms Tidal.Collar.Piece.join_paired
#print axioms Tidal.Collar.compensate
#print axioms Tidal.Collar.Compatible.extra
#print axioms Tidal.Collar.Compatible.combined
#print axioms Tidal.Collar.Close.fast
#print axioms Tidal.Tiling.floor_width
#print axioms Tidal.Exposure.sweep
#print axioms Tidal.Exposure.late
#print axioms Tidal.Exposure.selected
#print axioms Tidal.Exposure.trigger
#print axioms Tidal.Exposure.Regular.light
#print axioms Tidal.Exposure.Regular.envelope
#print axioms Tidal.Exposure.duration
#print axioms Tidal.Exposure.bounded
#print axioms Tidal.Exposure.linear
#print axioms Tidal.Exposure.Strip.controls_cost
#print axioms Tidal.Exposure.Strip.integral
#print axioms Tidal.Exposure.choose
#print axioms Tidal.Barrier.weighted
#print axioms Tidal.Barrier.chart
#print axioms Tidal.Barrier.smooth_clock
#print axioms Tidal.Barrier.dexponent
#print axioms Tidal.Barrier.propagate
#print axioms Tidal.Barrier.choose
#print axioms Tidal.Barrier.improve
#print axioms Tidal.Weighted.Control.exponential
#print axioms Tidal.Weighted.Control.vanish
#print axioms Tidal.Weighted.Control.transport
#print axioms Tidal.Weighted.Control.resize
#print axioms Tidal.Weighted.Control.release
#print axioms Tidal.Amplify.Input.grad_le
#print axioms Tidal.Amplify.Background.source
#print axioms Tidal.Amplify.Background.estimate
#print axioms Tidal.Amplify.total_pos
#print axioms Tidal.Evolve.commute
#print axioms Tidal.Evolve.Driven.jet_curve
#print axioms Tidal.Evolve.Driven.bound
#print axioms Tidal.Evolve.Driven.contact
#print axioms Tidal.Evolve.compare
#print axioms Tidal.Meridian.direction
#print axioms Tidal.Meridian.change_at
#print axioms Tidal.Meridian.law
#print axioms Tidal.Meridian.d_arc
#print axioms Tidal.Meridian.driven
#print axioms Tidal.Meridian.light_bounds
#print axioms Tidal.Meridian.wave
#print axioms Tidal.Meridian.gradient
#print axioms Tidal.Meridian.reference
#print axioms Tidal.Moor.conserved
#print axioms Tidal.Moor.diff
#print axioms Tidal.Moor.radial
#print axioms Tidal.Moor.energy_radial
#print axioms Tidal.Moor.replacement
#print axioms Tidal.Moor.Ready.exists_run
#print axioms Tidal.Moor.back
#print axioms Tidal.Moor.single
#print axioms Tidal.Moor.return_strip
#print axioms Tidal.Quadrature.slope_f
#print axioms Tidal.Quadrature.slope_q
#print axioms Tidal.Quadrature.extend
#print axioms Tidal.Quadrature.World.inverse
#print axioms Tidal.Quadrature.Solution.momentum
#print axioms Tidal.Quadrature.Solution.valid
#print axioms Tidal.Quadrature.Solution.loop
#print axioms Tidal.Quadrature.Solution.rebuild
#print axioms Tidal.Quadrature.Solution.through
#print axioms Tidal.Recover.partial_time
#print axioms Tidal.Recover.integrate
#print axioms Tidal.Recover.low
#print axioms Tidal.Recover.defect_time
#print axioms Tidal.Recover.Low.propagate
#print axioms Tidal.Recover.unweight
#print axioms Tidal.Recover.Low.strip
#print axioms Tidal.Recover.recovery
#print axioms Tidal.Pilot.Form.angular_deriv
#print axioms Tidal.Pilot.Form.momentum
#print axioms Tidal.Pilot.Form.travel
#print axioms Tidal.Pilot.Form.estimate
#print axioms Tidal.Pilot.valid
#print axioms Tidal.Impulse.Limit.min_wave
#print axioms Tidal.Impulse.Limit.shift
#print axioms Tidal.Impulse.axial
#print axioms Tidal.Impulse.slip
#print axioms Tidal.Impulse.Slip.gradients
#print axioms Tidal.Impulse.Slip.gradient
#print axioms Tidal.Impulse.Slip.force
#print axioms Tidal.Impulse.compact
#print axioms Tidal.Impulse.drift
#print axioms Tidal.Pilot.Form.confined
#print axioms Tidal.Pilot.System.flight
#print axioms Tidal.Pilot.System.unique
#print axioms Tidal.Pilot.divergence
#print axioms Tidal.Pilot.System.jacobian
#print axioms Tidal.Pilot.System.preserves
#print axioms Tidal.Pilot.System.deck
#print axioms Tidal.Pilot.translation
#print axioms Tidal.Pilot.wrap_bound
#print axioms Tidal.Pilot.Lift.loss
#print axioms Tidal.Pilot.lift_limit
#print axioms Tidal.Pilot.depart
#print axioms Tidal.Pilot.losses
#print axioms Tidal.Impulse.arrive
#print axioms Tidal.Impulse.discarded
#print axioms Tidal.Horizon.vanishes
#print axioms Tidal.Horizon.Shrinks.inward
#print axioms Tidal.Horizon.agreement
#print axioms Tidal.Horizon.compare
#print axioms Tidal.Reduced.sol
#print axioms Tidal.Reduced.domain
#print axioms Tidal.Reduced.inside
#print axioms Tidal.Reduced.Pulled.unique
#print axioms Tidal.Reduced.radial
#print axioms Tidal.Reduced.Radial.through
#print axioms Tidal.Reduced.Radial.light
#print axioms Tidal.Horizon.remaining
#print axioms Tidal.Horizon.residual
#print axioms Tidal.Reduced.Radial.travel
#print axioms Tidal.Reduced.Radial.doubled
#print axioms Tidal.Reduced.backward
#print axioms Tidal.Reduced.Radial.support
#print axioms Tidal.Reduced.forward
#print axioms Tidal.Reduced.causal
#print axioms Tidal.Reduced.drive_eq
#print axioms Tidal.Reduced.escort
#print axioms Tidal.Reduced.comparison
#print axioms Tidal.Mosaic.Room.local_eq
#print axioms Tidal.Mosaic.exists_solution
#print axioms Tidal.Regularity.lift_iff
#print axioms Tidal.Regularity.continuous
#print axioms Tidal.Mosaic.Assembly.close
#print axioms Tidal.Mosaic.transport
#print axioms Tidal.Mosaic.Assembly.fixed
#print axioms Tidal.Mosaic.Assembly.observer
#print axioms Tidal.Mosaic.Assembly.covered
#print axioms Tidal.Tiling.Pattern.chart
#print axioms Tidal.Tiling.Replacement.protect
#print axioms Tidal.Regularity.respond
#print axioms Tidal.Regularity.partial_bound
#print axioms Tidal.Regularity.Approaches.observable
#print axioms Tidal.Regularity.tolerance_curve
#print axioms Tidal.Regularity.orbit_local
#print axioms Tidal.Regularity.orbit_compact
#print axioms Tidal.Reduced.smooth_path
#print axioms Tidal.Reduced.path_eq
#print axioms Tidal.Reduced.compact_flow
#print axioms Tidal.Mosaic.select
#print axioms Tidal.Mosaic.many
#print axioms Tidal.Mosaic.Selected.closed
#print axioms Tidal.Mosaic.Batch.shelter
#print axioms Tidal.Mosaic.Batch.radial_tail
#print axioms Tidal.Mosaic.Batch.lost
#print axioms Tidal.Mosaic.Batch.deleted
#print axioms Tidal.Mosaic.Batch.lands_at
#print axioms Tidal.Mosaic.Batch.keeps
#print axioms Tidal.Island.tracks
#print axioms Tidal.Island.Zone.comparison
#print axioms Tidal.Horizon.destination
#print axioms Tidal.Island.Zone.sample_eq
#print axioms Tidal.Island.refuge
#print axioms Tidal.Island.Ends.kasner
#print axioms Tidal.Island.destination
#print axioms Tidal.Island.length_rate
#print axioms Tidal.Island.falling
#print axioms Tidal.Mosaic.Batch.endings
#print axioms Tidal.Mosaic.Batch.passenger
#print axioms Tidal.Prescription.lusin
#print axioms Tidal.Prescription.almost
#print axioms Tidal.Prescription.margin
#print axioms Tidal.Prescription.arrange
#print axioms Tidal.Prescription.design
#print axioms Tidal.Voyage.momentum
#print axioms Tidal.Voyage.destination
#print axioms Tidal.Voyage.lift
#print axioms Tidal.Voyage.density
#print axioms Tidal.Prescription.arcs
#print axioms Tidal.Prescription.normal_budget
#print axioms Tidal.Prescription.flight_budget
#print axioms Tidal.Prescription.trial
#print axioms Tidal.Prescription.rare
#print axioms Tidal.Prescription.realized
#print axioms Tidal.Prescription.passengers
#print axioms Tidal.Prescription.diagonal_sequence
#print axioms Tidal.Prescription.typical
#print axioms Tidal.Prescription.Moving.stops
#print axioms Tidal.Prescription.Moving.constant
#print axioms Tidal.Regularity.family
#print axioms Tidal.Regularity.joint_derivatives
#print axioms Tidal.Regularity.parameter
#print axioms Tidal.Prescription.smooth
#print axioms Tidal.Prescription.identify
#print axioms Tidal.Prescription.dense
#print axioms Tidal.Prescription.approximate
#print axioms Tidal.Prescription.tag_profile
#print axioms Tidal.Prescription.ending
#print axioms Tidal.Prescription.relabel
#print axioms Tidal.Prescription.Moving.shift
#print axioms Tidal.Prescription.Assigned.shift
#print axioms Tidal.Regularity.combined
#print axioms Tidal.Regularity.Approaches.extend
#print axioms Tidal.Regularity.Approaches.read
#print axioms Tidal.Regularity.SmoothLimit.near
#print axioms Tidal.Regularity.preserve
#print axioms Tidal.Marked.evolves
#print axioms Tidal.Marked.data
#print axioms Tidal.Marked.derivative
#print axioms Tidal.Marked.shift_rate
#print axioms Tidal.Marked.positive
#print axioms Tidal.Marked.nonnegative
#print axioms Tidal.Marked.minimum
#print axioms Tidal.Marked.identities
#print axioms Tidal.Marked.measured
#print axioms Tidal.Marked.geometry
#print axioms Tidal.Marked.Converges.joint
#print axioms Tidal.Marked.Converges.strict
#print axioms Tidal.Marked.Converges.uniform
#print axioms Tidal.Marked.volume_limit
#print axioms Tidal.Marked.Converges.fraction
#print axioms Tidal.Prescription.Approximation.physical
#print axioms Tidal.Prescription.Regular.position
#print axioms Tidal.Prescription.typical_data
#print axioms Tidal.Prescription.limits
#print axioms Tidal.Prescription.Tracks.limit
#print axioms Tidal.Prescription.Guided.constant
#print axioms Tidal.Prescription.stop
#print axioms Tidal.Prescription.original
#print axioms Tidal.LongWave.band
#print axioms Tidal.LongWave.bound
#print axioms Tidal.LongWave.safe
#print axioms Tidal.LongWave.recurrence
#print axioms Tidal.LongWave.select
#print axioms Tidal.LongWave.crossing
#print axioms Tidal.LongWave.far
#print axioms Tidal.LongWave.draw
#print axioms Tidal.LongWave.approach
#print axioms Tidal.LongWave.force
#print axioms Tidal.LongWave.Entry.initial
#print axioms Tidal.LongWave.Entry.slow
#print axioms Tidal.LongWave.Entry.speed
#print axioms Tidal.LongWave.budget
#print axioms Tidal.LongWave.sequence
#print axioms Tidal.LongWave.wide
#print axioms Tidal.Homogeneous.uniform
#print axioms Tidal.Homogeneous.Uniform.invariant
#print axioms Tidal.Homogeneous.Uniform.branch
#print axioms Tidal.Homogeneous.Branch.p_eq
#print axioms Tidal.Homogeneous.Branch.H_eq
#print axioms Tidal.Homogeneous.Branch.roots
#print axioms Tidal.Homogeneous.Roots.between
#print axioms Tidal.Homogeneous.Branch.observation
#print axioms Tidal.Homogeneous.Branch.spectrum
#print axioms Tidal.Homogeneous.shape
#print axioms Tidal.Homogeneous.Branch.kasner
#print axioms Tidal.Homogeneous.Branch.light
#print axioms Tidal.Homogeneous.start
#print axioms Tidal.Homogeneous.example_of_ratio
#print axioms Tidal.Homogeneous.Branch.transport
#print axioms Tidal.Homogeneous.Branch.destination
#print axioms Tidal.Homogeneous.Branch.lift
#print axioms Tidal.Homogeneous.Branch.labels
#print axioms Tidal.Insertion.law
#print axioms Tidal.Insertion.metric_act
#print axioms Tidal.Insertion.cost
#print axioms Tidal.Insertion.repeat_piece
#print axioms Tidal.Insertion.develop
#print axioms Tidal.Insertion.integral
#print axioms Tidal.Insertion.explicit
#print axioms Tidal.Insertion.Varies.slice
#print axioms Tidal.Insertion.vary
#print axioms Tidal.Insertion.valid
#print axioms Tidal.Insertion.interior
#print axioms Tidal.Insertion.rim
#print axioms Tidal.Insertion.unchanged
#print axioms Tidal.Insertion.approach
#print axioms Tidal.Insertion.place
#print axioms Tidal.Insertion.choose
#print axioms Tidal.Insertion.later
#print axioms Tidal.Insertion.Chosen.single
#print axioms Tidal.Insertion.Chosen.many
#print axioms Tidal.Insertion.Copy.shelter
#print axioms Tidal.Insertion.Copy.normal
#print axioms Tidal.Insertion.Copy.carries
#print axioms Tidal.Insertion.Copy.momentum_bound
#print axioms Tidal.Insertion.Copy.stays
#print axioms Tidal.Insertion.Copy.bound
#print axioms Tidal.Insertion.Copy.arcs
#print axioms Tidal.Insertion.Copy.normals
#print axioms Tidal.Insertion.Copy.route
#print axioms Tidal.Insertion.near
#print axioms Tidal.Insertion.flight_budget
#print axioms Tidal.Insertion.trial
#print axioms Tidal.Insertion.sequence
#print axioms Tidal.Insertion.split
#print axioms Tidal.Insertion.Split.arcs
#print axioms Tidal.Insertion.covered
#print axioms Tidal.Insertion.start
#print axioms Tidal.Insertion.prescribe
#print axioms Tidal.HorizonGap.twin
#print axioms Tidal.HorizonGap.d_defect
#print axioms Tidal.HorizonGap.strict_heat
#print axioms Tidal.HorizonGap.strict_defect
#print axioms Tidal.HorizonGap.Twin.d_error
#print axioms Tidal.HorizonGap.Twin.ordered
#print axioms Tidal.HorizonGap.Twin.faster
#print axioms Tidal.HorizonGap.Twin.longer
#print axioms Tidal.HorizonGap.torque
#print axioms Tidal.HorizonGap.cost
#print axioms Tidal.HorizonGap.Twin.control
#print axioms Tidal.HorizonGap.finite
#print axioms Tidal.HorizonGap.positive_gap
#print axioms Tidal.HorizonGap.early
#print axioms Tidal.HorizonGap.accumulate
#print axioms Tidal.HorizonGap.comparison
#print axioms Tidal.Ribbon.action
#print axioms Tidal.Ribbon.fan_det
#print axioms Tidal.Ribbon.no_overlap
#print axioms Tidal.Ribbon.spread
#print axioms Tidal.Ribbon.fixed
#print axioms Tidal.Ribbon.power
#print axioms Tidal.Ribbon.exceptional
#print axioms Tidal.Ribbon.entrance
#print axioms Tidal.Ribbon.horizon
#print axioms Tidal.LongCurve.parameters
#print axioms Tidal.LongCurve.direction
#print axioms Tidal.LongCurve.finite
#print axioms Tidal.LongCurve.typical_size
#print axioms Tidal.LongCurve.density
#print axioms Tidal.LongCurve.along
#print axioms Tidal.LongCurve.select
#print axioms Tidal.LongCurve.nearby
#print axioms Tidal.LongCurve.slope
#print axioms Tidal.LongCurve.Family.regular
#print axioms Tidal.LongCurve.Family.variation
#print axioms Tidal.LongCurve.Family.approaches
#print axioms Tidal.LongCurve.Family.safe
#print axioms Tidal.LongCurve.Family.protects
#print axioms Tidal.LongCurve.curve
#print axioms Tidal.Geometry.Model.spatial
#print axioms Tidal.Geometry.Model.orthonormal
#print axioms Tidal.Geometry.Model.smooth_metric
#print axioms Tidal.Geometry.Model.periodic_metric
#print axioms Tidal.Geometry.Model.twist_eq
#print axioms Tidal.Geometry.Model.bracket_eq
#print axioms Tidal.Geometry.Model.connection_eq
#print axioms Tidal.Geometry.Model.riemann_eq
#print axioms Tidal.Geometry.Model.vacuum
#print axioms Tidal.Geometry.Model.balance
#print axioms Tidal.Geometry.Model.expansion_clock
#print axioms Tidal.Geometry.Model.L
#print axioms Tidal.Geometry.Model.shape_eq
#print axioms Tidal.Geometry.Model.sum_eq
#print axioms Tidal.Geometry.Model.positive_expansion
#print axioms Tidal.Geometry.Model.pi_eq
#print axioms Tidal.Geometry.Model.tidal_eq
#print axioms Tidal.Geometry.Model.index_eq
#print axioms Tidal.Geometry.Model.scalar_curvature
#print axioms Tidal.Geometry.Model.curvature_fraction
#print axioms Tidal.Geometry.Model.hamiltonian
#print axioms Tidal.Geometry.Model.fraction
#print axioms Tidal.Geometry.Model.momentum
#print axioms Tidal.Geometry.Model.gauss
#print axioms Tidal.Geometry.Model.codazzi
#print axioms Tidal.Geometry.Model.smooth_scalar
#print axioms Tidal.Replica.Represents.copy
#print axioms Tidal.Replica.Copy.length
#print axioms Tidal.Replica.Copy.lapse
#print axioms Tidal.Replica.Copy.width
#print axioms Tidal.Replica.Copy.rates
#print axioms Tidal.Replica.Copy.angular
#print axioms Tidal.Replica.Copy.physical
#print axioms Tidal.Replica.Copy.tidal
#print axioms Tidal.Replica.Copy.scalar
#print axioms Tidal.Replica.Reference.rank
#print axioms Tidal.Replica.Represents.rank
#print axioms Tidal.Replica.split_rank
#print axioms Tidal.Replica.Represents.tail
#print axioms Tidal.Surge.contrast_rate
#print axioms Tidal.Surge.thin
#print axioms Tidal.Surge.twist_ratio
#print axioms Tidal.Surge.density_kept
#print axioms Tidal.Surge.recurrent
#print axioms Tidal.Surge.frequent
#print axioms Tidal.Surge.follows
#print axioms Tidal.Surge.golden
#print axioms Tidal.Surge.strong
#print axioms Tidal.Surge.twice
#print axioms Tidal.Surge.gap
#print axioms Tidal.Surge.alternative
#print axioms Tidal.Surge.energy_change
#print axioms Tidal.Surge.speed_change
#print axioms Tidal.Surge.tall
#print axioms Tidal.Surge.loss
#print axioms Tidal.Surge.wall_ratio
#print axioms Tidal.Surge.sweep
#print axioms Tidal.Surge.unique
#print axioms Tidal.Surge.windows
#print axioms Tidal.Surge.reserve_sq
#print axioms Tidal.Surge.inflation
#print axioms Tidal.Surge.depletion
#print axioms Tidal.Surge.finite_causal
#print axioms Tidal.Surge.lifetime
#print axioms Tidal.Surge.excess_pos
#print axioms Tidal.Surge.dominance
#print axioms Tidal.Surge.tensors
#print axioms Tidal.Surge.strength
#print axioms Tidal.Surge.peak_scalar
#print axioms Tidal.Surge.peak_powers
#print axioms Tidal.Surge.peak_negative
#print axioms Tidal.Surge.peak_balance
#print axioms Tidal.Geometry.Model.transform
#print axioms Tidal.Geometry.Model.observer
#print axioms Tidal.Geometry.Model.difference
#print axioms Tidal.Geometry.Model.imaginary
#print axioms Tidal.Replica.Copy.magnetic
#print axioms Tidal.Replica.Copy.peak_ratio
#print axioms Tidal.Passage.uniformly
#print axioms Tidal.Passage.Peak.location
#print axioms Tidal.Passage.Peak.unique
#print axioms Tidal.Passage.Peak.strict
#print axioms Tidal.Passage.axial_rate
#print axioms Tidal.Passage.reading
#print axioms Tidal.Passage.Site.even_error
#print axioms Tidal.Passage.Site.odd_error
#print axioms Tidal.Passage.Site.fraction
#print axioms Tidal.Passage.Peak.normal
#print axioms Tidal.Passage.Peak.measurable
#print axioms Tidal.Passage.Peak.invariant
#print axioms Tidal.Passage.Site.accuracy
#print axioms Tidal.Passage.Site.along
#print axioms Tidal.Passage.ideal
#print axioms Tidal.Passage.Band.normal
#print axioms Tidal.Passage.Band.moving
#print axioms Tidal.Passage.causal_limit
#print axioms Tidal.Replica.Copy.curve
#print axioms Tidal.Replica.Copy.axial
#print axioms Tidal.Replica.Copy.peak_curved
#print axioms Tidal.Replica.Copy.quotient
#print axioms Tidal.Replica.Copy.intrinsic
#print axioms Tidal.Replica.Copy.angular_speed
#print axioms Tidal.Replica.Path.integrated
#print axioms Tidal.Passage.optimum
#print axioms Tidal.Passage.invariant_limit
#print axioms Tidal.Passage.recurrent
#print axioms Tidal.Passage.remaining
#print axioms Tidal.Passage.summit
#print axioms Tidal.Passage.all_peaks
#print axioms Tidal.Replica.Represents.normal
#print axioms Tidal.Replica.Cylinder.normal
#print axioms Tidal.Replica.Normal.every
#print axioms Tidal.Replica.Normal.lifetime
#print axioms Tidal.Replica.Normal.record
#print axioms Tidal.Replica.Normal.strength
#print axioms Tidal.Replica.Normal.blowup
#print axioms Tidal.Replica.Normal.gap
#print axioms Tidal.Replica.Normal.calibration
#print axioms Tidal.Panorama.distance
#print axioms Tidal.Panorama.duration
#print axioms Tidal.Panorama.room
#print axioms Tidal.Panorama.available
#print axioms Tidal.Panorama.balance
#print axioms Tidal.Panorama.invariant
#print axioms Tidal.Panorama.measured
#print axioms Tidal.Panorama.calibration
#print axioms Tidal.Panorama.uniqueness
#print axioms Tidal.Panorama.Estimate.relative
#print axioms Tidal.Panorama.Estimate.integrated
#print axioms Tidal.Panorama.root_change
#print axioms Tidal.Panorama.Estimate.axis
#print axioms Tidal.Panorama.start
#print axioms Tidal.Panorama.uniform
#print axioms Tidal.Panorama.throughout
#print axioms Tidal.Panorama.spin_bound
#print axioms Tidal.Panorama.maximum
#print axioms Tidal.Panorama.windows
#print axioms Tidal.Replica.Vertical.fixed
#print axioms Tidal.Replica.Vertical.homothety
#print axioms Tidal.Replica.Reference.jacobian
#print axioms Tidal.Replica.Reference.recover
#print axioms Tidal.Replica.Reference.locate
#print axioms Tidal.Replica.Reference.smooth_position
#print axioms Tidal.Replica.Reference.smooth_coordinates
#print axioms Tidal.Replica.Reference.metric
#print axioms Tidal.Replica.Copy.bounds
#print axioms Tidal.Replica.Copy.at_peak
#print axioms Tidal.Replica.periods
#print axioms Tidal.Replica.Cylinder.boxes
#print axioms Tidal.Replica.Inside.derivatives
#print axioms Tidal.Replica.Cylinder.profile
#print axioms Tidal.Replica.Cylinder.ends
#print axioms Tidal.Passage.Site.oriented_rate
#print axioms Tidal.Passage.Band.encounter
#print axioms Tidal.Replica.Copy.infer
#print axioms Tidal.Replica.Normal.infer
#print axioms Tidal.Replica.Path.instrument
#print axioms Tidal.Replica.Path.impulse
#print axioms Tidal.Replica.Path.observed
#print axioms Tidal.Circuit.positive
#print axioms Tidal.Circuit.slit
#print axioms Tidal.Circuit.regular
#print axioms Tidal.Circuit.continuous_angle
#print axioms Tidal.Circuit.winding
#print axioms Tidal.Circuit.radial
#print axioms Tidal.Circuit.pole
#print axioms Tidal.Circuit.ray
#print axioms Tidal.Circuit.traverse
#print axioms Tidal.Replica.Copy.tetrad_nonzero
#print axioms Tidal.Replica.Represents.circuit
#print axioms Tidal.Replica.crossing
#print axioms Tidal.Prism.locate
#print axioms Tidal.Prism.read_rate
#print axioms Tidal.Prism.read_scaled
#print axioms Tidal.Prism.read_wave
#print axioms Tidal.Prism.rate_image
#print axioms Tidal.Prism.wave_image
#print axioms Tidal.Prism.smooth
#print axioms Tidal.Expansion.compareEigenvalues
#print axioms Tidal.Prism.fit
#print axioms Tidal.Prism.comparison
#print axioms Tidal.Prism.throughout
#print axioms Tidal.Prism.windows
#print axioms Tidal.Prism.invariants
#print axioms Tidal.Prism.limits
#print axioms Tidal.Prism.index_value
#print axioms Tidal.Prism.zero_model
#print axioms Tidal.Prism.stability
#print axioms Tidal.Prism.magnetic_bound
#print axioms Tidal.Prism.readings
#print axioms Tidal.Replica.Copy.matrices
#print axioms Tidal.Replica.Copy.prism
#print axioms Tidal.Replica.sweep
#print axioms Tidal.Replica.departure
#print axioms Tidal.Replica.ends
#print axioms Tidal.Replica.Path.predicted
#print axioms Tidal.Replica.Path.from_event
#print axioms Tidal.Replica.Path.electric
#print axioms Tidal.Replica.Normal.electric
#print axioms Tidal.Polarity.iteration
#print axioms Tidal.Polarity.preserves
#print axioms Tidal.Polarity.pull
#print axioms Tidal.Polarity.positive
#print axioms Tidal.Polarity.full
#print axioms Tidal.Polarity.ergodic
#print axioms Tidal.full_section
#print axioms Tidal.ergodic_prod_gauss
#print axioms Tidal.Polarity.smooth
#print axioms Tidal.Polarity.lift
#print axioms Tidal.Polarity.small
#print axioms Tidal.Polarity.Regular.diff
#print axioms Tidal.Polarity.Typical.transfer
#print axioms Tidal.Polarity.resolved
#print axioms Tidal.Polarity.mass
#print axioms Tidal.Polarity.frequency
#print axioms Tidal.Polarity.increment
#print axioms Tidal.Polarity.contribution
#print axioms Tidal.Polarity.by_era
#print axioms Tidal.Polarity.threshold
#print axioms Tidal.Polarity.around
#print axioms Tidal.Polarity.clock
#print axioms Tidal.Polarity.ideal_clock
#print axioms Tidal.Polarity.eventually_subset
#print axioms Tidal.Polarity.faithful
#print axioms Tidal.Polarity.Law.read
#print axioms Tidal.Polarity.Law.interval
#print axioms Tidal.Polarity.Law.full
#print axioms Tidal.Polarity.Law.era
#print axioms Tidal.Polarity.standard
#print axioms Tidal.Polarity.Gauge.law
#print axioms Tidal.Polarity.area
#print axioms Tidal.Polarity.proper
#print axioms Tidal.Polarity.Clocked.limit
#print axioms Tidal.Latitude.symmetry
#print axioms Tidal.Latitude.increasing
#print axioms Tidal.Latitude.recover_shape
#print axioms Tidal.Latitude.read_recover
#print axioms Tidal.Latitude.read_window
#print axioms Tidal.Latitude.step
#print axioms Tidal.Latitude.Accurate.iterate
#print axioms Tidal.Latitude.model_accuracy
#print axioms Tidal.Latitude.axis_reading
#print axioms Tidal.Latitude.nondegenerate
#print axioms Tidal.Latitude.polar_fast
#print axioms Tidal.Latitude.precise
#print axioms Tidal.Latitude.Precise.resolution
#print axioms Tidal.Latitude.upward
#print axioms Tidal.Latitude.recorded
#print axioms Tidal.Latitude.measured
#print axioms Tidal.Latitude.spike
#print axioms Tidal.Latitude.Lists.enumeration
#print axioms Tidal.Latitude.Lists.frequency
#print axioms Tidal.Latitude.clocks
#print axioms Tidal.Spike.shift_identity
#print axioms Tidal.Spike.exact_test
#print axioms Tidal.Spike.repeated
#print axioms Tidal.Spike.starts
#print axioms Tidal.Spike.bin
#print axioms Tidal.Spike.transport
#print axioms Tidal.Spike.length_rate
#print axioms Tidal.Spike.by_prefix
#print axioms Tidal.Spike.distribution
#print axioms Tidal.Spike.heinzle_uggla
#print axioms Tidal.Spike.era_rate
#print axioms Tidal.Aperture.traces
#print axioms Tidal.Aperture.regular
#print axioms Tidal.Aperture.approximation
#print axioms Tidal.Aperture.trace_limit
#print axioms Tidal.Aperture.pair_angle
#print axioms Tidal.Aperture.profile
#print axioms Tidal.Aperture.at_pole
#print axioms Tidal.Aperture.away
#print axioms Tidal.Aperture.length_eq
#print axioms Tidal.Aperture.circumference
#print axioms Tidal.Aperture.ratio_limit
#print axioms Tidal.Aperture.length_scale
#print axioms Tidal.Aperture.arc_limit
#print axioms Tidal.Aperture.separation
#print axioms Tidal.Aperture.span_bounds
#print axioms Tidal.Aperture.many
#print axioms Tidal.Aperture.horizon
#print axioms Tidal.Summits.powers
#print axioms Tidal.Summits.even_mag
#print axioms Tidal.Summits.odd_mix
#print axioms Tidal.Summits.lip
#print axioms Tidal.Summits.recovery
#print axioms Tidal.Latitude.exponential
#print axioms Tidal.Summits.precise
#print axioms Tidal.Summits.accurate
#print axioms Tidal.Summits.reads
#print axioms Tidal.Summits.thresholds
#print axioms Tidal.Summits.decisions
#print axioms Tidal.Summits.list
#print axioms Tidal.Summits.rate
#print axioms Tidal.Summits.reserves
#print axioms Tidal.Summits.normal_gauge
#print axioms Tidal.Summits.parametric
#print axioms Tidal.Summits.clocks
#print axioms Tidal.Summits.derivative
#print axioms Tidal.Summits.bracket
#print axioms Tidal.Summits.density
#print axioms Tidal.Summits.bracket_log
#print axioms Tidal.Summits.correction
#print axioms Tidal.Summits.elapsed
#print axioms Tidal.Summits.ratio_limit
#print axioms Tidal.Summits.normal_limit
#print axioms Tidal.Summits.flight_limit
#print axioms Tidal.Summits.transfer
#print axioms Tidal.Transits.form
#print axioms Tidal.Transits.expose
#print axioms Tidal.Transits.compare
#print axioms Tidal.Transits.relative
#print axioms Tidal.Transits.stable
#print axioms Tidal.Transits.integrated
#print axioms Tidal.Transits.Path.terminal
#print axioms Tidal.Transits.Path.integrated
#print axioms Tidal.Transits.spans
#print axioms Tidal.Transits.Span.connect
#print axioms Tidal.Transits.Span.unique
#print axioms Tidal.Transits.Span.exists_event
#print axioms Tidal.Transits.Span.earlier
#print axioms Tidal.Transits.Span.crossing_zero
#print axioms Tidal.Transits.Span.before
#print axioms Tidal.Transits.peaks
#print axioms Tidal.Transits.precise
#print axioms Tidal.Transits.summits_stream
#print axioms Tidal.Transits.event_precision
#print axioms Tidal.Transits.passages_stream
#print axioms Tidal.Transits.true_time
#print axioms Tidal.Transits.Stream.lists
#print axioms Tidal.Transits.Stream.area
#print axioms Tidal.Transits.Stream.normal
#print axioms Tidal.Transits.Stream.flight
#print axioms Tidal.Transits.d_offset
#print axioms Tidal.Transits.Travel.optical
#print axioms Tidal.Transits.Travel.shifts
#print axioms Tidal.Transits.Travel.monotone
#print axioms Tidal.Transits.Travel.zero
#print axioms Tidal.Transits.relative_bound
#print axioms Tidal.Transits.control
#print axioms Tidal.Transits.calibrate
#print axioms Tidal.Transits.uniform
#print axioms Tidal.Images.spread
#print axioms Tidal.Images.local_error
#print axioms Tidal.Images.adjacent
#print axioms Tidal.Images.records
#print axioms Tidal.Images.partition
#print axioms Tidal.Images.Histogram.average
#print axioms Tidal.Images.Tracks.test
#print axioms Tidal.Images.Tracks.law
#print axioms Tidal.Images.radial
#print axioms Tidal.Images.phase
#print axioms Tidal.Images.endpoints
#print axioms Tidal.Images.windows
#print axioms Tidal.Images.integrated
#print axioms Tidal.Images.follows
#print axioms Tidal.Images.uniformly
#print axioms Tidal.Images.law
#print axioms Tidal.Images.event_law
#print axioms Tidal.Transits.first_half
#print axioms Tidal.Transits.second_half
#print axioms Tidal.Transits.Span.sandwich
#print axioms Tidal.Transits.divide
#print axioms Tidal.Transits.wing
#print axioms Tidal.Transits.Admissible.ready
#print axioms Tidal.Transits.Admissible.precise
#print axioms Tidal.Transits.blocks
#print axioms Tidal.Transits.selected
#print axioms Tidal.Transits.Stream.retained
#print axioms Tidal.Transits.Stream.series
#print axioms Tidal.Transits.optional
#print axioms Tidal.Transits.optional_blocks
#print axioms Tidal.Transits.rest
#print axioms Tidal.Transits.entire
#print axioms Tidal.Ranging.uniform
#print axioms Tidal.Ranging.scalar
#print axioms Tidal.Ranging.least
#print axioms Tidal.Ranging.greatest
#print axioms Tidal.Ranging.leading
#print axioms Tidal.Ranging.conditioning
#print axioms Tidal.Ranging.sharp
#print axioms Tidal.Ranging.weight_eq
#print axioms Tidal.Ranging.root_bound
#print axioms Tidal.Ranging.Point.reserve
#print axioms Tidal.Ranging.Point.locate
#print axioms Tidal.Ranging.Point.noiseless
#print axioms Tidal.Ranging.Point.noisy
#print axioms Tidal.Ranging.Point.polynomial
#print axioms Tidal.Ranging.Point.raw
#print axioms Tidal.Ranging.Point.exact_side
#print axioms Tidal.Ranging.Point.report
#print axioms Tidal.Ranging.sites
#print axioms Tidal.Ranging.simultaneous
#print axioms Tidal.Ranging.clocks
#print axioms Tidal.Ranging.Reading.compare
#print axioms Tidal.Ranging.along
#print axioms Tidal.Letter.Logbook.weighted_error
#print axioms Tidal.Letter.Actual.weighted_reading
#print axioms Tidal.Slices.step
#print axioms Tidal.Slices.phase_eq
#print axioms Tidal.Slices.domain_at
#print axioms Tidal.Slices.common
#print axioms Tidal.Slices.common_ae
#print axioms Tidal.Slices.universal
#print axioms Tidal.Slices.crossing
#print axioms Tidal.Slices.fixed
#print axioms Tidal.Slices.radial
#print axioms Tidal.BandFlux.recover
#print axioms Tidal.BandFlux.inverse
#print axioms Tidal.BandFlux.volume_jet
#print axioms Tidal.BandFlux.area
#print axioms Tidal.BandFlux.flux
#print axioms Tidal.BandFlux.measurable_layer
#print axioms Tidal.BandFlux.finite
#print axioms Tidal.BandFlux.exhaust
#print axioms Tidal.BandFlux.exact_count
#print axioms Tidal.BandFlux.measurable_count
#print axioms Tidal.BandFlux.countflux
#print axioms Tidal.BandFlux.avoid
#print axioms Tidal.BandFlux.moving
#print axioms Tidal.BandFlux.excluded
#print axioms Tidal.BandFlux.narrow
#print axioms Tidal.BandFlux.contrast_bound
#print axioms Tidal.BandFlux.summable_contrast
#print axioms Tidal.BandFlux.deep
#print axioms Tidal.WordEnergy.Line.bounds
#print axioms Tidal.WordEnergy.evaluate
#print axioms Tidal.WordEnergy.interval
#print axioms Tidal.WordEnergy.split
#print axioms Tidal.WordEnergy.flatten
#print axioms Tidal.WordEnergy.target
#print axioms Tidal.WordEnergy.complete
#print axioms Tidal.WordEnergy.separate
#print axioms Tidal.WordEnergy.convergence
#print axioms Tidal.WordEnergy.translate
#print axioms Tidal.WordEnergy.bit
#print axioms Tidal.WordEnergy.words
#print axioms Tidal.WordEnergy.one_bit
#print axioms Tidal.PhaseRate.decay
#print axioms Tidal.PhaseRate.evaluate
#print axioms Tidal.PhaseRate.weights
#print axioms Tidal.PhaseRate.accuracy
#print axioms Tidal.PhaseRate.gain_cost
#print axioms Tidal.PhaseRate.whole
#print axioms Tidal.PhaseRate.era
#print axioms Tidal.PhaseRate.bit
#print axioms Tidal.Waiting.excluded
#print axioms Tidal.Waiting.bound
#print axioms Tidal.Waiting.moving
#print axioms Tidal.Waiting.date
#print axioms Tidal.Waiting.slow
#print axioms Tidal.Waiting.order
#print axioms Tidal.Waiting.radial
#print axioms Tidal.ArealCost.dshear
#print axioms Tidal.ArealCost.dP
#print axioms Tidal.ArealCost.dlog_n
#print axioms Tidal.ArealCost.dlog_D
#print axioms Tidal.ArealCost.Bound.amplitude
#print axioms Tidal.ArealCost.derivative
#print axioms Tidal.ArealCost.Bound.rate_bound
#print axioms Tidal.ArealCost.integral
#print axioms Tidal.ArealCost.area
#print axioms Tidal.Chronicles.origin
#print axioms Tidal.Chronicles.journey
#print axioms Tidal.Chronicles.restart
#print axioms Tidal.Chronicles.Device.incidence
#print axioms Tidal.Chronicles.Origin.stream
#print axioms Tidal.Chronicles.causal
#print axioms Tidal.Chronicles.normal
#print axioms Tidal.Chronicles.flight
#print axioms Tidal.Chronicles.launched
#print axioms Tidal.Chronicles.unique
#print axioms Tidal.Chronicles.ordered
#print axioms Tidal.Chronicles.retained
#print axioms Tidal.Chronicles.Origin.ensuing
#print axioms Tidal.Chronicles.Origin.delay
#print axioms Tidal.Chronicles.any_time
#print axioms Tidal.Chronicles.census
#print axioms Tidal.Chronicles.weighted
#print axioms Tidal.Chronicles.attached
#print axioms Tidal.Chronicles.brackets
#print axioms Tidal.Chronicles.response
#print axioms Tidal.Chronicles.histogram
#print axioms Tidal.Chronicles.uphill
#print axioms Tidal.Chronicles.half
#print axioms Tidal.Chronicles.Origin.level_time
#print axioms Tidal.Chronicles.Origin.dual
#print axioms Tidal.Chronicles.Origin.interleave
#print axioms Tidal.Chronicles.polar
#print axioms Tidal.Chronicles.polar_windows
#print axioms Tidal.Prism.read_amplitude
#print axioms Tidal.Prism.prototype
#print axioms Tidal.Prism.intensity_law
#print axioms Tidal.Prism.variation
#print axioms Tidal.Prism.small_trace
#print axioms Tidal.Prism.limit_power
#print axioms Tidal.Prism.approaching
#print axioms Tidal.Prism.approaching_all
#print axioms Tidal.Prism.spread
#print axioms Tidal.Prism.clearance
#print axioms Tidal.Prism.margin
#print axioms Tidal.Prism.departure
#print axioms Tidal.Images.reciprocal
#print axioms Tidal.Images.nearby
#print axioms Tidal.Images.edge_error
#print axioms Tidal.Images.synchronous
#print axioms Tidal.Images.characteristic
#print axioms Tidal.Images.intensity
#print axioms Tidal.Images.strong
#print axioms Tidal.Images.visible
#print axioms Tidal.Chronicles.intensity_shift
#print axioms Tidal.Chronicles.visible
#print axioms Tidal.Volterra.open_paths
#print axioms Tidal.Volterra.lift_cont
#print axioms Tidal.Volterra.remainder
#print axioms Tidal.Volterra.differential
#print axioms Tidal.Volterra.superpose
#print axioms Tidal.Volterra.derivative
#print axioms Tidal.Volterra.gain
#print axioms Tidal.Volterra.reverse
#print axioms Tidal.Volterra.transform_deriv
#print axioms Tidal.Volterra.residual_derivative
#print axioms Tidal.Volterra.Solves.smooth
#print axioms Tidal.Volterra.family
#print axioms Tidal.Volterra.Family.variational
#print axioms Tidal.Volterra.Family.density
#print axioms Tidal.Volterra.Generates.work
#print axioms Tidal.Volterra.Generates.symmetric
#print axioms Tidal.Volterra.Family.form
#print axioms Tidal.Volterra.Family.clock
#print axioms Tidal.Volterra.Family.exact_flow
#print axioms Tidal.Volterra.Exact.regular
#print axioms Tidal.Volterra.Exact.inverse
#print axioms Tidal.Volterra.Clock.compactify
#print axioms Tidal.Volterra.Clock.integrate
#print axioms Tidal.Volterra.Runs.unique
#print axioms Tidal.Volterra.Runs.finish
#print axioms Tidal.Volterra.Solves.run
#print axioms Tidal.Volterra.Evolution.identify
#print axioms Tidal.Volterra.Evolution.terminal
#print axioms Tidal.Optical.full
#print axioms Tidal.Optical.energy_smooth
#print axioms Tidal.Optical.field_smooth
#print axioms Tidal.Optical.differentiate
#print axioms Tidal.Optical.canonical
#print axioms Tidal.Optical.mass_term
#print axioms Tidal.Optical.density
#print axioms Tidal.Optical.square_at
#print axioms Tidal.Optical.profile_limit
#print axioms Tidal.Optical.regular_iff
#print axioms Tidal.Optical.cyclic
#print axioms Tidal.Optical.momentum
#print axioms Tidal.Optical.dphase
#print axioms Tidal.Optical.dtime
#print axioms Tidal.Optical.evolution
#print axioms Tidal.Optical.finite
#print axioms Tidal.Volterra.Solves.descend
#print axioms Tidal.Volterra.Evolution.unique
#print axioms Tidal.Optical.Travel.proper
#print axioms Tidal.Optical.Travel.arrives
#print axioms Tidal.Optical.Travel.ends
#print axioms Tidal.Optical.Travel.tends
#print axioms Tidal.Optical.momentum_land
#print axioms Tidal.Optical.Travel.through
#print axioms Tidal.Optical.Travel.recover
#print axioms Tidal.Optical.Travel.uniform
#print axioms Tidal.Optical.Travel.area
#print axioms Tidal.Optical.Travel.generic
#print axioms Tidal.Optical.Travel.canonical_bound
#print axioms Tidal.Optical.Travel.uniform_strip
#print axioms Tidal.Optical.Travel.forward
#print axioms Tidal.Optical.Travel.inverse_on
#print axioms Tidal.Optical.Travel.backward
#print axioms Tidal.Optical.Bundle.decompose
#print axioms Tidal.Optical.Bundle.volume_preserving
#print axioms Tidal.Optical.maps
#print axioms Tidal.Optical.Travel.volume_preserving
#print axioms Tidal.Optical.Travel.onto
#print axioms Tidal.Optical.Travel.inverse
#print axioms Tidal.Optical.Travel.inverse_smooth
#print axioms Tidal.Optical.Travel.inverse_uniform
#print axioms Tidal.Volterra.derivatives
#print axioms Tidal.Volterra.jets
#print axioms Tidal.Optical.Travel.smooth_limit
#print axioms Tidal.Optical.Travel.homeo
#print axioms Tidal.Uniqueness.Terminal.of_tail
#print axioms Tidal.Generic.Survey.settlement
#print axioms Tidal.Optical.height_zero
#print axioms Tidal.Optical.mass_coefficient
#print axioms Tidal.Optical.energy_limit
#print axioms Tidal.Optical.scaled
#print axioms Tidal.Optical.deficit
#print axioms Tidal.Optical.alignment
#print axioms Tidal.Optical.aligned
#print axioms Tidal.Optical.Travel.almost
#print axioms Tidal.Optical.Travel.joint
#print axioms Tidal.MotionPeak.first
#print axioms Tidal.MotionPeak.second
#print axioms Tidal.MotionPeak.connection
#print axioms Tidal.MotionPeak.boost_bound
#print axioms Tidal.MotionPeak.slow
#print axioms Tidal.MotionPeak.speed
#print axioms Tidal.MotionPeak.central_slope
#print axioms Tidal.MotionPeak.negative
#print axioms Tidal.MotionPeak.classify
#print axioms Tidal.MotionPeak.uniform
#print axioms Tidal.MotionPeak.late
#print axioms Tidal.MotionPeak.stationary
#print axioms Tidal.MotionPeak.necessary
#print axioms Tidal.MotionPeak.fall
#print axioms Tidal.MotionPeak.Walk.interior
#print axioms Tidal.MotionPeak.Walk.crosses
#print axioms Tidal.MotionPeak.Walk.unique
#print axioms Tidal.MotionPeak.Walk.ends
#print axioms Tidal.MotionPeak.Walk.local_max
#print axioms Tidal.MotionPeak.Walk.summit
#print axioms Tidal.MotionPeak.Walk.single
#print axioms Tidal.MotionPeak.Walk.strict
#print axioms Tidal.MotionPeak.stationary_angle
#print axioms Tidal.MotionPeak.cancel
#print axioms Tidal.MotionPeak.polynomial
#print axioms Tidal.MotionPeak.comparison
#print axioms Tidal.MotionPeak.identities
#print axioms Tidal.MotionPeak.read
#print axioms Tidal.MotionPeak.accuracy
#print axioms Tidal.MotionPeak.accurate
#print axioms Tidal.MotionPeak.increasing
#print axioms Tidal.MotionPeak.below
#print axioms Tidal.MotionPeak.thresholds
#print axioms Tidal.MotionPeak.decisions
#print axioms Tidal.MotionPeak.rational
#print axioms Tidal.MotionPeak.bound
#print axioms Tidal.MotionPeak.small
#print axioms Tidal.MotionPeak.charge
#print axioms Tidal.MotionPeak.travel
#print axioms Tidal.MotionPeak.stay
#print axioms Tidal.MotionPeak.launch
#print axioms Tidal.MotionPeak.proper_force
#print axioms Tidal.MotionPeak.gradient
#print axioms Tidal.MotionPeak.force_le
#print axioms Tidal.MotionPeak.impulse
#print axioms Tidal.MotionPeak.coframe
#print axioms Tidal.MotionPeak.projection
#print axioms Tidal.MotionPeak.variation
#print axioms Tidal.MotionPeak.distance
#print axioms Tidal.MotionPeak.maxima
#print axioms Tidal.MotionPeak.minima
#print axioms Tidal.MotionPeak.incidence
#print axioms Tidal.MotionPeak.readout
#print axioms Tidal.MotionPeak.walks
#print axioms Tidal.MotionPeak.enumerates
#print axioms Tidal.MotionPeak.calibrated
#print axioms Tidal.MotionPeak.kept
#print axioms Tidal.MotionPeak.laws
#print axioms Tidal.MotionPeak.image
#print axioms Tidal.MotionPeak.center
#print axioms Tidal.MotionPeak.compare_s
#print axioms Tidal.MotionPeak.speed_floor
#print axioms Tidal.MotionPeak.clocks
#print axioms Tidal.MotionPeak.bounded_delay
#print axioms Tidal.MotionPeak.pair
#print axioms Tidal.MotionPeak.correspond
#print axioms Tidal.MotionPeak.position
#print axioms Tidal.MotionPeak.before
#print axioms Tidal.MotionPeak.normal_tests
#print axioms Tidal.MotionPeak.close_tests
#print axioms Tidal.MotionPeak.agree
#print axioms Tidal.MotionPeak.sweeps
#print axioms Tidal.MotionPeak.era
#print axioms Tidal.Trim.preceding
#print axioms Tidal.Trim.Stable.lower
#print axioms Tidal.Trim.longest_le
#print axioms Tidal.Trim.visible
#print axioms Tidal.Trim.Census.trim
#print axioms Tidal.Trim.Census.law
#print axioms Tidal.Trim.Result.deletion
#print axioms Tidal.Trim.census
#print axioms Tidal.Trim.record
#print axioms Tidal.Trim.area
#print axioms Tidal.Trim.double
#print axioms Tidal.Tally.around
#print axioms Tidal.Tally.head
#print axioms Tidal.Tally.digit
#print axioms Tidal.Tally.all
#print axioms Tidal.Tally.measured
#print axioms Tidal.Tally.area
#print axioms Tidal.Tally.curvature
#print axioms Tidal.Tally.time
#print axioms Tidal.Tally.flight
#print axioms Tidal.Tally.normal
#print axioms Tidal.Tally.calendar
#print axioms Tidal.Tally.common
#print axioms Tidal.Tally.extended
#print axioms Tidal.Tally.difference
#print axioms Tidal.Tally.shift
#print axioms Tidal.Tally.uniform
#print axioms Tidal.Tally.clamp
#print axioms Tidal.Tally.Estimate.slope
#print axioms Tidal.Tally.Estimate.limit
#print axioms Tidal.Tally.estimate
#print axioms Tidal.Tally.denoms
#print axioms Tidal.Tally.offset
#print axioms Tidal.Tally.interval
#print axioms Tidal.Tally.recenter
#print axioms Tidal.Tally.directly
#print axioms Tidal.Tally.restarted
#print axioms Tidal.Tally.Estimate.top
#print axioms Tidal.Tally.rebased
#print axioms Tidal.Tally.locate
#print axioms Tidal.Tally.level
#print axioms Tidal.Tally.report
#print axioms Tidal.Tally.free
#print axioms Tidal.Tally.stationary
#print axioms Tidal.Tally.reverse
#print axioms Tidal.Forecast.accuracy
#print axioms Tidal.Forecast.cost
#print axioms Tidal.Forecast.Band.correct
#print axioms Tidal.Forecast.precision
#print axioms Tidal.Forecast.date
#print axioms Tidal.Forecast.fits
#print axioms Tidal.Forecast.large
#print axioms Tidal.Forecast.sharp
#print axioms Tidal.Forecast.compare
#print axioms Tidal.Forecast.forecast
#print axioms Tidal.Forecast.path
#print axioms Tidal.Forecast.rule
#print axioms Tidal.Forecast.limit
#print axioms Tidal.Forecast.exact_reading
#print axioms Tidal.Forecast.sites
#print axioms Tidal.Forecast.measure_height
#print axioms Tidal.Forecast.common_rule
#print axioms Tidal.Sundial.series
#print axioms Tidal.Sundial.falling
#print axioms Tidal.Sundial.static_clock
#print axioms Tidal.Sundial.residual
#print axioms Tidal.Sundial.both
#print axioms Tidal.Sundial.geodesic
#print axioms Tidal.Sundial.normal
#print axioms Tidal.Sundial.simple
#print axioms Tidal.Sundial.critical
#print axioms Tidal.Sundial.balance_time
#print axioms Tidal.Sundial.entire
#print axioms Tidal.Sundial.central
#print axioms Tidal.Sundial.power
#print axioms Tidal.Sundial.gaps
#print axioms Tidal.Sundial.transfer
#print axioms Tidal.Sundial.timing
#print axioms Tidal.Sundial.measured
#print axioms Tidal.Sundial.regular
#print axioms Tidal.Readout.models
#print axioms Tidal.Readout.Model.phase
#print axioms Tidal.Readout.test
#print axioms Tidal.Readout.checked
#print axioms Tidal.Readout.room_iff
#print axioms Tidal.Readout.Room.ratio
#print axioms Tidal.Readout.Close.room
#print axioms Tidal.Readout.iff_budget
#print axioms Tidal.Readout.budget_limit
#print axioms Tidal.Readout.adaptive
#print axioms Tidal.Readout.calibrated
#print axioms Tidal.Readout.capacity
#print axioms Tidal.Readout.at_cost
#print axioms Tidal.Readout.automatic
#print axioms Tidal.Readout.logarithmic
#print axioms Tidal.Readout.reported_test
#print axioms Tidal.Readout.true_test
#print axioms Tidal.Readout.reported
#print axioms Tidal.Readout.room_of_lt
#print axioms Tidal.Readout.Lengths.law
#print axioms Tidal.Critical.quadratic
#print axioms Tidal.Critical.cubic
#print axioms Tidal.Critical.segment
#print axioms Tidal.Critical.first
#print axioms Tidal.Critical.identity
#print axioms Tidal.Critical.asymptotic
#print axioms Tidal.Critical.diverges
#print axioms Tidal.Critical.ray_of
#print axioms Tidal.Critical.ray
#print axioms Tidal.Critical.excursions
#print axioms Tidal.Critical.threshold
#print axioms Tidal.Critical.Ray.power_id
#print axioms Tidal.Critical.Ray.lower
#print axioms Tidal.Critical.Ray.near
#print axioms Tidal.Critical.Ray.safe
#print axioms Tidal.Critical.Ray.maximum
#print axioms Tidal.Critical.high
#print axioms Tidal.Critical.converges
#print axioms Tidal.Critical.limit_worst
#print axioms Tidal.Critical.relative
#print axioms Tidal.Critical.maximizers
#print axioms Tidal.Critical.equality
#print axioms Tidal.Critical.outside
#print axioms Tidal.Letter.middle_sorted
#print axioms Tidal.Letter.gaps_sorted
#print axioms Tidal.Letter.gap_clearance
#print axioms Tidal.Readout.five
#print axioms Tidal.Readout.decode
#print axioms Tidal.Readout.extracts
#print axioms Tidal.Readout.exists_five
#print axioms Tidal.Readout.Reading.From.regular
#print axioms Tidal.Readout.Reading.From.clearance
#print axioms Tidal.Readout.Reading.From.year_eq
#print axioms Tidal.Readout.Reading.From.branch
#print axioms Tidal.Dial.quiet_bare
#print axioms Tidal.Letter.sufficient.mono
#print axioms Tidal.Letter.Logbook.Zoom.calibration
#print axioms Tidal.Letter.Actual.relative_clock
#print axioms Tidal.Readout.same_years
#print axioms Tidal.Readout.read_dates
#print axioms Tidal.Readout.both_clocks
#print axioms Tidal.Readout.phase_eq
#print axioms Tidal.Readout.ahead_congr
#print axioms Tidal.Readout.read_budget
#print axioms Tidal.Readout.rapid
#print axioms Tidal.Readout.distance_pos
#print axioms Tidal.Readout.comparison
#print axioms Tidal.Readout.relative
#print axioms Tidal.Readout.relative_margin
#print axioms Tidal.Readout.span
#print axioms Tidal.Readout.bounded
#print axioms Tidal.Readout.Bounded.top
#print axioms Tidal.Readout.Bounded.units
#print axioms Tidal.Readout.Bounded.covers
#print axioms Tidal.Readout.guard
#print axioms Tidal.Readout.accuracy
#print axioms Tidal.Readout.Fits.covers
#print axioms Tidal.Readout.Fits.room
#print axioms Tidal.Readout.successful
#print axioms Tidal.Readout.shorter
#print axioms Tidal.Readout.sufficient_precision
#print axioms Tidal.Readout.modest
#print axioms Tidal.Readout.truncate
#print axioms Tidal.Readout.part
#print axioms Tidal.Readout.limit_ratio
#print axioms Tidal.Readout.full_reserve
#print axioms Tidal.Readout.directions
#print axioms Tidal.Readout.simultaneous
#print axioms Tidal.Conservation.primitive_of
#print axioms Tidal.Conservation.Primitive.unique
#print axioms Tidal.Conservation.integral
#print axioms Tidal.Conservation.monodromy
#print axioms Tidal.Conservation.circulation
#print axioms Tidal.Conservation.periodic_iff
#print axioms Tidal.Conservation.momentum_eq
#print axioms Tidal.Conservation.closed
#print axioms Tidal.Conservation.dual
#print axioms Tidal.Conservation.charge_at
#print axioms Tidal.Conservation.shift
#print axioms Tidal.Conservation.single_valued
#print axioms Tidal.Conservation.swap
#print axioms Tidal.Conservation.wave_f
#print axioms Tidal.Conservation.mixed_q
#print axioms Tidal.Conservation.wave_χ
#print axioms Tidal.Conservation.orthogonal
#print axioms Tidal.Conservation.spatial_zero
#print axioms Tidal.Conservation.derivative
#print axioms Tidal.Conservation.square
#print axioms Tidal.Conservation.lever_pos
#print axioms Tidal.Conservation.averaging
#print axioms Tidal.Conservation.identity
#print axioms Tidal.Conservation.decay
#print axioms Tidal.Conservation.rate
#print axioms Tidal.Conservation.strict
#print axioms Tidal.Conservation.equality
#print axioms Tidal.Conservation.motionless
#print axioms Tidal.Conservation.no_shear
#print axioms Tidal.Conservation.frozen
#print axioms Tidal.Conservation.homogeneous
#print axioms Tidal.Conservation.drop
#print axioms Tidal.Conservation.equality_iff
#print axioms Tidal.Records.Window.segment
#print axioms Tidal.Records.rates
#print axioms Tidal.Records.gauss
#print axioms Tidal.Records.response
#print axioms Tidal.Records.flexible
#print axioms Tidal.Records.homogeneous
#print axioms Tidal.Records.invariant
#print axioms Tidal.Records.scalar
#print axioms Tidal.Records.Copies.crossings
#print axioms Tidal.Records.Copies.pair
#print axioms Tidal.Records.peaks_iff
#print axioms Tidal.Records.normal_pair
#print axioms Tidal.Records.normal_scale
#print axioms Tidal.Records.strength
#print axioms Tidal.Records.window_eq
#print axioms Tidal.Records.common
#print axioms Tidal.Records.laws
#print axioms Tidal.Records.timed
#print axioms Tidal.Records.sampling
#print axioms Tidal.Records.normal
#print axioms Tidal.Records.flight
#print axioms Tidal.Records.arc
#print axioms Tidal.Records.split
#print axioms Tidal.FreeFall.unit
#print axioms Tidal.FreeFall.charges
#print axioms Tidal.FreeFall.components
#print axioms Tidal.FreeFall.shift
#print axioms Tidal.FreeFall.cancel
#print axioms Tidal.FreeFall.impulse
#print axioms Tidal.FreeFall.dx
#print axioms Tidal.FreeFall.dy
#print axioms Tidal.FreeFall.db
#print axioms Tidal.FreeFall.parallel
#print axioms Tidal.FreeFall.drive
#print axioms Tidal.FreeFall.follows
#print axioms Tidal.FreeFall.Geodesic.strict
#print axioms Tidal.FreeFall.frame
#print axioms Tidal.FreeFall.covariant
#print axioms Tidal.FreeFall.lift
#print axioms Tidal.FreeFall.local_law
#print axioms Tidal.FreeFall.geodesic
#print axioms Tidal.FreeFall.seconds
#print axioms Tidal.FreeFall.once
#print axioms Tidal.FreeFall.duration
#print axioms Tidal.FreeFall.arrival
#print axioms Tidal.FreeFall.change_lift
#print axioms Tidal.FreeFall.stays
#print axioms Tidal.FreeFall.confined
#print axioms Tidal.FreeFall.trapped
#print axioms Tidal.FreeFall.horizon
#print axioms Tidal.FreeFall.onboard
#print axioms Tidal.FreeFall.late
#print axioms Tidal.FreeFall.interior
#print axioms Tidal.FreeFall.start
#print axioms Tidal.FreeFall.terminal
#print axioms Tidal.FreeFall.settles
#print axioms Tidal.FreeFall.free
#print axioms Tidal.FreeFall.launch
#print axioms Tidal.FreeFall.position
#print axioms Tidal.FreeFall.index_eq
#print axioms Tidal.FreeFall.free_at
#print axioms Tidal.FreeFall.normals
#print axioms Tidal.FreeFall.journeys
#print axioms Tidal.FreeFall.prescribe
#print axioms Tidal.FreeFall.angular
#print axioms Tidal.FreeFall.derivative
#print axioms Tidal.FreeFall.clock_rate
#print axioms Tidal.Arrivals.bound
#print axioms Tidal.Arrivals.avoids
#print axioms Tidal.Arrivals.budget
#print axioms Tidal.Arrivals.null
#print axioms Tidal.Arrivals.travels
#print axioms Tidal.Arrivals.destination
#print axioms Tidal.Arrivals.momentum
#print axioms Tidal.Arrivals.normals
#print axioms Tidal.Arrivals.geodesics
#print axioms Tidal.Arrivals.cover
#print axioms Tidal.Arrivals.pull
#print axioms Tidal.Arrivals.stand
#print axioms Tidal.Arrivals.move
#print axioms Tidal.Arrivals.regular
#print axioms Tidal.Arrivals.inserted
#print axioms Tidal.Arrivals.event_limit
#print axioms Tidal.Arrivals.wrapped
#print axioms Tidal.Arrivals.Fits.standing
#print axioms Tidal.Arrivals.Fits.moving
#print axioms Tidal.Arrivals.Fits.fixed
#print axioms Tidal.Arrivals.Fits.approximation
#print axioms Tidal.Arrivals.Fits.convergence
#print axioms Tidal.Arrivals.Fits.full
#print axioms Tidal.Arrivals.assign
#print axioms Tidal.Arrivals.original
#print axioms Tidal.Arrivals.ending
#print axioms Tidal.Arrivals.starting
#print axioms Tidal.Universal.catalogue
#print axioms Tidal.Universal.approximate
#print axioms Tidal.Universal.near
#print axioms Tidal.Universal.recurrent
#print axioms Tidal.Universal.transfer
#print axioms Tidal.Universal.increasing
#print axioms Tidal.Universal.allowance
#print axioms Tidal.Universal.extract
#print axioms Tidal.Universal.lift
#print axioms Tidal.Universal.constant
#print axioms Tidal.Universal.regular
#print axioms Tidal.Universal.evaluate
#print axioms Tidal.Universal.initial
#print axioms Tidal.Universal.local_bound
#print axioms Tidal.Universal.dense
#print axioms Tidal.Universal.family
#print axioms Tidal.Universal.radial
#print axioms Tidal.Universal.ending
#print axioms Tidal.Universal.original
#print axioms Tidal.Universal.starting
#print axioms Tidal.Focus.Rate.equation
#print axioms Tidal.Focus.Field.change
#print axioms Tidal.Focus.Field.along
#print axioms Tidal.Focus.joint
#print axioms Tidal.Focus.compact
#print axioms Tidal.Focus.Rate.slope
#print axioms Tidal.Focus.Strip.change
#print axioms Tidal.Focus.Strip.Period.move
#print axioms Tidal.Focus.Strip.maximum
#print axioms Tidal.Focus.unique
#print axioms Tidal.Focus.linear
#print axioms Tidal.Focus.unit
#print axioms Tidal.Focus.unique_best
#print axioms Tidal.Focus.Strip.Period.adjoint
#print axioms Tidal.Focus.regular
#print axioms Tidal.Focus.implicit
#print axioms Tidal.Focus.Strip.vary
#print axioms Tidal.Focus.Strip.Varies.linearized
#print axioms Tidal.Focus.Strip.Varies.shifted
#print axioms Tidal.Focus.Strip.add_boundary
#print axioms Tidal.Focus.Strip.Varies.action
#print axioms Tidal.Focus.Strip.Varies.first
#print axioms Tidal.Focus.Strip.Max.direction
#print axioms Tidal.Focus.Strip.Max.normal
#print axioms Tidal.Focus.Strip.longest
#print axioms Tidal.Focus.laws
#print axioms Tidal.Focus.preserve
#print axioms Tidal.Focus.nonpositive
#print axioms Tidal.Focus.Strip.Varies.quadratic
#print axioms Tidal.Focus.Strip.Longest.test
#print axioms Tidal.Focus.Strip.Longest.trial
#print axioms Tidal.Focus.Strip.index_eq
#print axioms Tidal.Focus.Strip.Longest.ratio
#print axioms Tidal.Focus.Strip.Longest.growth_rate
#print axioms Tidal.Focus.square
#print axioms Tidal.Focus.Strip.saving_pos
#print axioms Tidal.Focus.Strip.identity
#print axioms Tidal.Focus.Strip.Longest.balance
#print axioms Tidal.Focus.Strip.Longest.endpoints
#print axioms Tidal.Focus.Strip.Longest.estimate
#print axioms Tidal.Focus.Strip.time_limit
#print axioms Tidal.Focus.partial_t
#print axioms Tidal.Focus.partial_x
#print axioms Tidal.Focus.initial
#print axioms Tidal.Focus.lapse_rate
#print axioms Tidal.Focus.periodic
#print axioms Tidal.Focus.curvature
#print axioms Tidal.Focus.remaining
#print axioms Tidal.Focus.trace
#print axioms Tidal.Focus.strict
#print axioms Tidal.Focus.Clock.disk
#print axioms Tidal.Focus.Clock.trip
#print axioms Tidal.Focus.finite
#print axioms Tidal.Focus.minimum
#print axioms Tidal.Focus.collar
#print axioms Tidal.Focus.section_mean
#print axioms Tidal.Focus.lower
#print axioms Tidal.Focus.upper
#print axioms Tidal.Focus.gain_pos
#print axioms Tidal.Focus.price
#print axioms Tidal.Focus.lower_cost
#print axioms Tidal.Focus.Collar.bounds
#print axioms Tidal.Focus.Collar.cost
#print axioms Tidal.Focus.gap_pos
#print axioms Tidal.Focus.Collar.limit
#print axioms Tidal.Focus.focusing
#print axioms Tidal.Focus.travel_length
#print axioms Tidal.Focus.projection
#print axioms Tidal.Focus.Watch.normalize
#print axioms Tidal.Focus.Watch.duration
#print axioms Tidal.Focus.Watch.lifetime
#print axioms Tidal.Focus.observer
#print axioms Tidal.Focus.observers
#print axioms Tidal.Paths.chord
#print axioms Tidal.Paths.causal
#print axioms Tidal.Paths.Past.secant
#print axioms Tidal.Paths.Past.distance
#print axioms Tidal.Paths.Past.graph
#print axioms Tidal.Paths.Graph.cont
#print axioms Tidal.Paths.sample
#print axioms Tidal.Paths.Short.window
#print axioms Tidal.Paths.Graph.margin
#print axioms Tidal.Paths.Short.diff
#print axioms Tidal.Paths.Graph.converges
#print axioms Tidal.Paths.Margin.compare
#print axioms Tidal.Paths.Graph.watch
#print axioms Tidal.Paths.Graph.duration
#print axioms Tidal.Paths.Past.duration
#print axioms Tidal.Paths.focusing
#print axioms Tidal.Paths.lifetime
#print axioms Tidal.Paths.Route.Causal.measurable
#print axioms Tidal.Paths.Route.Causal.integrable
#print axioms Tidal.Paths.Route.Causal.past
#print axioms Tidal.Paths.Route.Causal.limit
#print axioms Tidal.Paths.Route.focusing
#print axioms Tidal.Focus.twist_bound
#print axioms Tidal.Focus.Collar.size
#print axioms Tidal.Focus.gain_limit
#print axioms Tidal.Focus.Collar.gap_eq
#print axioms Tidal.Paths.Route.Causal.bound
#print axioms Tidal.Paths.Route.Runs.reaches
#print axioms Tidal.Paths.Route.Runs.position
#print axioms Tidal.Paths.Route.Causal.optical
#print axioms Tidal.Paths.Route.Runs.optical
#print axioms Tidal.Paths.Route.Runs.path
#print axioms Tidal.Paths.Route.Runs.copies
#print axioms Tidal.Paths.Route.Runs.record
#print axioms Tidal.Paths.root_compare
#print axioms Tidal.Paths.bound
#print axioms Tidal.Paths.Route.Causal.width
#print axioms Tidal.Paths.Route.Runs.ceiling
#print axioms Tidal.Paths.proper_order
#print axioms Tidal.Paths.Route.Runs.upper
#print axioms Tidal.Paths.Timelike.clock
#print axioms Tidal.Paths.tangent
#print axioms Tidal.Paths.rides
#print axioms Tidal.Paths.realize
#print axioms Tidal.Paths.gain
#print axioms Tidal.Paths.diff_retarded
#print axioms Tidal.Paths.changes
#print axioms Tidal.Paths.choice
#print axioms Tidal.Paths.operate
#print axioms Tidal.Paths.fraction
#print axioms Tidal.Paths.achieves
#print axioms Tidal.Paths.Timelike.upper
#print axioms Tidal.Paths.change_unit
#print axioms Tidal.Paths.rescale
#print axioms Tidal.Paths.Timelike.single
#print axioms Tidal.Paths.Route.Runs.single
#print axioms Tidal.Dilation.related
#print axioms Tidal.Dilation.Related.lapse
#print axioms Tidal.Dilation.Related.expansion
#print axioms Tidal.Dilation.shift_diff
#print axioms Tidal.Dilation.Related.fixed
#print axioms Tidal.Dilation.Related.frame
#print axioms Tidal.Dilation.Related.metric
#print axioms Tidal.Dilation.dilation
#print axioms Tidal.Dilation.Related.index
#print axioms Tidal.Dilation.Related.measured
#print axioms Tidal.Dilation.Related.observer
#print axioms Tidal.Dilation.Related.geodesic
#print axioms Tidal.Dilation.Related.elapsed
#print axioms Tidal.Dilation.Related.remaining
#print axioms Tidal.Dilation.tangent
#print axioms Tidal.Dilation.Related.causal
#print axioms Tidal.Dilation.Related.duration
#print axioms Tidal.Dilation.Related.reach
#print axioms Tidal.Returns.derivative
#print axioms Tidal.Returns.segment
#print axioms Tidal.Returns.enclosure
#print axioms Tidal.Returns.earlier
#print axioms Tidal.Returns.origin
#print axioms Tidal.Returns.same
#print axioms Tidal.Returns.rebase
#print axioms Tidal.Returns.Initial.radial
#print axioms Tidal.Returns.Initial.entire
#print axioms Tidal.Returns.Initial.winds
#print axioms Tidal.Returns.Initial.nonzero
#print axioms Tidal.Returns.Initial.independent
#print axioms Tidal.Surge.squares
#print axioms Tidal.Surge.margin
#print axioms Tidal.Surge.separation
#print axioms Tidal.Invariant.coordinates
#print axioms Tidal.Invariant.real_test
#print axioms Tidal.Invariant.bound
#print axioms Tidal.Invariant.polynomial
#print axioms Tidal.Invariant.magnitude
#print axioms Tidal.Invariant.lower
#print axioms Tidal.Invariant.late
#print axioms Tidal.Invariant.comparison
#print axioms Tidal.Invariant.physical
#print axioms Tidal.Invariant.radial
#print axioms Tidal.Invariant.arc
#print axioms Tidal.Invariant.Growth.frames
#print axioms Tidal.Invariant.Growth.diverges
#print axioms Tidal.Invariant.Growth.blowup
#print axioms Tidal.Invariant.Growth.no_limit
#print axioms Tidal.Invariant.mixed
#print axioms Tidal.Invariant.clock
#print axioms Tidal.Invariant.remaining
#print axioms Tidal.Invariant.proper
#print axioms Tidal.Invariant.simultaneous
#print axioms Tidal.Invariant.all_normals
#print axioms Tidal.Invariant.Timed.diverges
#print axioms Tidal.Invariant.test
#print axioms Tidal.Invariant.free
#print axioms Tidal.Returns.Initial.poles
#print axioms Tidal.Returns.ascending
#print axioms Tidal.Returns.level
#print axioms Tidal.Returns.half
#print axioms Tidal.Returns.match_pair
#print axioms Tidal.Returns.alternate
#print axioms Tidal.Returns.Interleaves.read
#print axioms Tidal.Returns.windows
#print axioms Tidal.Returns.polar_law
#print axioms Tidal.Returns.Initial.axes
#print axioms Tidal.Returns.Initial.speed
#print axioms Tidal.Returns.distance
#print axioms Tidal.Returns.endpoint
#print axioms Tidal.Returns.extend
#print axioms Tidal.Returns.observe
#print axioms Tidal.Returns.remote
#print axioms Tidal.Returns.Initial.statistics
#print axioms Tidal.Returns.realize
#print axioms Tidal.Returns.sample
#print axioms Tidal.Returns.population
#print axioms Tidal.Returns.crossing
#print axioms Tidal.Returns.causal_segment
#print axioms Tidal.Returns.projection
#print axioms Tidal.Returns.Traverse.project
#print axioms Tidal.Returns.Traverse.travel
#print axioms Tidal.Returns.summit
#print axioms Tidal.Returns.top
#print axioms Tidal.Returns.maximum_iff
#print axioms Tidal.Returns.encounter
#print axioms Tidal.Returns.traversals
#print axioms Tidal.Returns.centers
#print axioms Tidal.Returns.golden_level
#print axioms Tidal.Returns.radical
#print axioms Tidal.Returns.thresholds
#print axioms Tidal.Returns.center_limit
#print axioms Tidal.Returns.sequence
#print axioms Tidal.Returns.alternative
#print axioms Tidal.Returns.separation
#print axioms Tidal.Returns.gap
#print axioms Tidal.Returns.Initial.behavior
#print axioms Tidal.Geometry.Model.raw_eq
#print axioms Tidal.Geometry.Model.smooth_raw
#print axioms Tidal.Preserve.differential
#print axioms Tidal.Preserve.rank
#print axioms Tidal.Preserve.smooth_sensor
#print axioms Tidal.Preserve.sensor_eq
#print axioms Tidal.Preserve.physical_eq
#print axioms Tidal.Preserve.smooth_physical
#print axioms Tidal.Preserve.value_eq
#print axioms Tidal.Preserve.observe
#print axioms Tidal.Preserve.scalar
#print axioms Tidal.Preserve.rank_stable
#print axioms Tidal.Preserve.spatial
#print axioms Tidal.Preserve.error_eq
#print axioms Tidal.Preserve.continuous_error
#print axioms Tidal.Preserve.square
#print axioms Tidal.Preserve.sobolev
#print axioms Tidal.Preserve.slice
#print axioms Tidal.Preserve.joint
#print axioms Tidal.Preserve.strict
#print axioms Tidal.Preserve.finite
#print axioms Tidal.Preserve.proximity
#print axioms Tidal.Preserve.destination
#print axioms Tidal.Preserve.target
#print axioms Tidal.Preserve.arrive
#print axioms Tidal.Preserve.normals
#print axioms Tidal.Preserve.flights
#print axioms Tidal.Preserve.outcome
#print axioms Tidal.Preserve.select
#print axioms Tidal.Preserve.ending
#print axioms Tidal.Preserve.original
#print axioms Tidal.Preserve.starting
#print axioms Tidal.Transport.radial
#print axioms Tidal.Transport.Radial.potentials
#print axioms Tidal.Transport.Radial.geodesic
#print axioms Tidal.Transport.Radial.normalized
#print axioms Tidal.Transport.Radial.velocity
#print axioms Tidal.Transport.Radial.connection
#print axioms Tidal.Transport.Radial.limit
#print axioms Tidal.Transport.Radial.canonical
#print axioms Tidal.Transport.Radial.settles
#print axioms Tidal.Transport.Radial.estimate
#print axioms Tidal.Transport.Radial.slope
#print axioms Tidal.Transport.Radial.energy
#print axioms Tidal.Transport.Radial.axial
#print axioms Tidal.Transport.decode_encode
#print axioms Tidal.Transport.encode_decode
#print axioms Tidal.Transport.smooth_encode
#print axioms Tidal.Transport.smooth_decode
#print axioms Tidal.Transport.Radial.clock
#print axioms Tidal.Transport.Radial.conjugate
#print axioms Tidal.Transport.Radial.formula
#print axioms Tidal.Transport.one_form
#print axioms Tidal.Transport.two_form
#print axioms Tidal.Transport.descend
#print axioms Tidal.Transport.Radial.finite
#print axioms Tidal.Transport.Radial.ends
#print axioms Tidal.Transport.Radial.times
#print axioms Tidal.Transport.Radial.plane
#print axioms Tidal.Transport.Radial.terminal
#print axioms Tidal.Transport.Radial.continuous
#print axioms Tidal.Transport.Radial.onto
#print axioms Tidal.Transport.Radial.diffeo
#print axioms Tidal.Transport.Radial.through
#print axioms Tidal.Transport.Radial.jets
#print axioms Tidal.Transport.Radial.light
#print axioms Tidal.Transport.Radial.travel_iff
#print axioms Tidal.Transport.Radial.travel
#print axioms Tidal.Transport.area_scale
#print axioms Tidal.Transport.conjugate_area
#print axioms Tidal.Transport.Radial.area
#print axioms Tidal.Transport.Radial.volume
#print axioms Tidal.Transport.Radial.plane_area
#print axioms Tidal.Transport.Radial.plane_onto
#print axioms Tidal.Transport.Radial.preserves
#print axioms Tidal.Transport.final_variation
#print axioms Tidal.Transport.Radial.displacement
#print axioms Tidal.Transport.Radial.position_bound
#print axioms Tidal.Transport.Radial.canonical_bound
#print axioms Tidal.Transport.Radial.uniform
#print axioms Tidal.Transport.Radial.uniform_strip
#print axioms Tidal.Transport.Radial.forward
#print axioms Tidal.Transport.Radial.finite_homeo
#print axioms Tidal.Transport.Radial.inverse_regular
#print axioms Tidal.Transport.Radial.homeomorphism
#print axioms Tidal.Transport.Radial.backward
#print axioms Tidal.Transport.fast
#print axioms Tidal.Transport.advance
#print axioms Tidal.Transport.Radial.aperture
#print axioms Tidal.Transport.Radial.difference
#print axioms Tidal.Transport.Radial.unbounded
#print axioms Tidal.Transport.Radial.sharp_strip
#print axioms Tidal.Transport.evolve_deck
#print axioms Tidal.Transport.orbit_add
#print axioms Tidal.Transport.elapsed_add
#print axioms Tidal.Transport.flow_deck
#print axioms Tidal.Transport.duration_deck
#print axioms Tidal.Transport.Radial.finish_deck
#print axioms Tidal.Transport.Radial.end_deck
#print axioms Tidal.Transport.Radial.terminal_pair
#print axioms Tidal.Transport.Radial.clear_plane
#print axioms Tidal.Transport.Radial.clear
#print axioms Tidal.Transport.Radial.regular_launch
#print axioms Tidal.Periods.Cell.commutes
#print axioms Tidal.Periods.Cell.descends
#print axioms Tidal.Periods.Cell.homeomorphism
#print axioms Tidal.Periods.Cell.compare
#print axioms Tidal.Periods.Cell.preserves
#print axioms Tidal.Periods.cylinder
#print axioms Tidal.Periods.full
#print axioms Tidal.Periods.finite
#print axioms Tidal.Periods.arrival
#print axioms Tidal.Periods.transverse
#print axioms Tidal.Periods.homeo
#print axioms Tidal.Periods.bounds
#print axioms Tidal.Periods.compact
#print axioms Tidal.Periods.local_uniform
#print axioms Tidal.Periods.sharp
#print axioms Tidal.Periods.backward
#print axioms Tidal.Periods.criterion
#print axioms Tidal.Periods.bijective
#print axioms Tidal.Periods.compact_inverse
#print axioms Tidal.Uniqueness.light_of_coarse
#print axioms Tidal.Uniqueness.Light.travel
#print axioms Tidal.Uniqueness.Light.terminal
#print axioms Tidal.Uniqueness.Terminal.of_square
#print axioms Tidal.Scattering.twist_wave
#print axioms Tidal.Uniqueness.unique
#print axioms Tidal.Periods.bounded_iff
#print axioms Tidal.Periods.coarse
#print axioms Tidal.Periods.reconstruct
#print axioms Tidal.Periods.distance_limit
#print axioms Tidal.Periods.finite_slice
#print axioms Tidal.Periods.reversible
#print axioms Tidal.Periods.homeomorphisms
#print axioms Tidal.Belt.ready
#print axioms Tidal.Belt.Central.constant
#print axioms Tidal.Belt.Central.safe
#print axioms Tidal.Belt.Central.frozen
#print axioms Tidal.Belt.Central.cool
#print axioms Tidal.Belt.Central.offset
#print axioms Tidal.Belt.Central.physical
#print axioms Tidal.Belt.interior
#print axioms Tidal.Belt.growing
#print axioms Tidal.Belt.covers
#print axioms Tidal.Belt.transfer
#print axioms Tidal.Belt.fourth
#print axioms Tidal.Belt.physical_gap
#print axioms Tidal.Belt.suppression
#print axioms Tidal.Belt.observation
#print axioms Tidal.Belt.equality
#print axioms Tidal.Belt.power
#print axioms Tidal.Belt.passages
#print axioms Tidal.Belt.measured
#print axioms Tidal.Belt.each
#print axioms Tidal.Belt.simultaneous
#print axioms Tidal.Tetrad.observe
#print axioms Tidal.Tetrad.Related.balance
#print axioms Tidal.Tetrad.Related.cuts
#print axioms Tidal.Tetrad.Related.dials
#print axioms Tidal.Tetrad.Related.precision
#print axioms Tidal.Tetrad.attached
#print axioms Tidal.Tetrad.launched
#print axioms Tidal.Tetrad.remaining_eq
#print axioms Tidal.Tetrad.branch
#print axioms Tidal.Tetrad.central
#print axioms Tidal.Tetrad.records
#print axioms Tidal.Tetrad.events
#print axioms Tidal.Tetrad.decode
#print axioms Tidal.Tetrad.timer
#print axioms Tidal.Tetrad.radial
#print axioms Tidal.Tetrad.speed
#print axioms Tidal.Tetrad.travel
#print axioms Tidal.Tetrad.away
#print axioms Tidal.Tetrad.plane
#print axioms Tidal.Tetrad.full
#print axioms Tidal.Tetrad.Normal.observe
#print axioms Tidal.Tetrad.Normal.later
#print axioms Tidal.Tetrad.Normal.left
#print axioms Tidal.Tetrad.normal_clock
#print axioms Tidal.Tetrad.normal
#print axioms Tidal.Tetrad.maximum
#print axioms Tidal.Tetrad.scalar_eq
#print axioms Tidal.Tetrad.arrives
#print axioms Tidal.Tetrad.geodesic
#print axioms Tidal.Tetrad.uniform
#print axioms Tidal.Tetrad.calibration
#print axioms Tidal.Tetrad.encounter
#print axioms Tidal.Tetrad.peaks
#print axioms Tidal.Tetrad.directions
#print axioms Tidal.Tetrad.drift
#print axioms Tidal.Tetrad.budget
#print axioms Tidal.Tetrad.margin
#print axioms Tidal.Tetrad.slice
#print axioms Tidal.Tetrad.extension
#print axioms Tidal.Tetrad.arrivals
#print axioms Tidal.Tetrad.fall
#print axioms Tidal.Tetrad.realize
#print axioms Tidal.Tetrad.Related.noise
#print axioms Tidal.Tetrad.Related.clearance
#print axioms Tidal.Tetrad.Related.regular
#print axioms Tidal.Tetrad.Related.five
#print axioms Tidal.Tetrad.band_iff
#print axioms Tidal.Tetrad.matrix
#print axioms Tidal.Tetrad.remains
#print axioms Tidal.Tetrad.gap
#print axioms Tidal.Tetrad.ratio_left
#print axioms Tidal.Tetrad.share
#print axioms Tidal.Generic.Standard.marginal
#print axioms Tidal.Tetrad.vacuum
#print axioms Tidal.Tetrad.stability
#print axioms Tidal.Tetrad.instrument_five
#print axioms Tidal.Tetrad.trigger
#print axioms Tidal.Tetrad.noisy_trigger
#print axioms Tidal.Tetrad.widths
#print axioms Tidal.Readout.clearance_units
#print axioms Tidal.Readout.bounded_in
#print axioms Tidal.Readout.successful_in
#print axioms Tidal.Readout.with_units
#print axioms Tidal.Tetrad.Related.unit_report
#print axioms Tidal.Tetrad.quoted
#print axioms Tidal.Tetrad.era_late
#print axioms Tidal.Tetrad.margin_iff
#print axioms Tidal.Tetrad.allowance
#print axioms Tidal.Tetrad.permitted
#print axioms Tidal.Tetrad.extract
#print axioms Tidal.Tetrad.decoded
#print axioms Tidal.Tetrad.simultaneous
#print axioms Tidal.Tetrad.lower_reading
#print axioms Tidal.Tetrad.floor
#print axioms Tidal.Tetrad.measured_floor
#print axioms Tidal.Tetrad.observable
#print axioms Tidal.Tetrad.fee_iff
#print axioms Tidal.Tetrad.margin_below
#print axioms Tidal.Tetrad.ample
#print axioms Tidal.Tetrad.reserve
#print axioms Tidal.Tetrad.shift_budget
#print axioms Tidal.Tetrad.shift_era
#print axioms Tidal.Tetrad.fee_ratio
#print axioms Tidal.Tetrad.price
#print axioms Tidal.Tetrad.proportion
#print axioms Tidal.Tetrad.guard_digit
#print axioms Tidal.Tetrad.fee_powers
#print axioms Tidal.Tetrad.snapshot
#print axioms Tidal.Transport.continuous_rest
#print axioms Tidal.Transport.gain_pos
#print axioms Tidal.Transport.Radial.adjusted
#print axioms Tidal.Transport.Radial.continuous_residual
#print axioms Tidal.Tetrad.intensity_eq
#print axioms Tidal.Tetrad.intensity_at
#print axioms Tidal.Tetrad.Related.resolves
#print axioms Tidal.Tetrad.Related.quiet
#print axioms Tidal.Tetrad.shift_bound
#print axioms Tidal.Tetrad.fast_field
#print axioms Tidal.Tetrad.slow_field
#print axioms Tidal.Tetrad.robust
#print axioms Tidal.Tetrad.still_lower
#print axioms Tidal.Tetrad.still_digits
#print axioms Tidal.Tetrad.selector
#print axioms Tidal.Tetrad.shoot
#print axioms Tidal.Tetrad.pinned
#print axioms Tidal.Tetrad.outside
#print axioms Tidal.Tetrad.exceptional
#print axioms Tidal.Tolerance.spread
#print axioms Tidal.Tolerance.circle
#print axioms Tidal.Tolerance.energy
#print axioms Tidal.Tolerance.sizes
#print axioms Tidal.Tolerance.reading
#print axioms Tidal.Tolerance.fits
#print axioms Tidal.Tolerance.phase_bounds
#print axioms Tidal.Tolerance.fraction_floor
#print axioms Tidal.Tetrad.share_bounds
#print axioms Tidal.Tetrad.tolerance_band
#print axioms Tidal.Tetrad.era_entropy
#print axioms Tidal.Tetrad.log_era
#print axioms Tidal.Tetrad.slow_radius
#print axioms Tidal.Projection.data
#print axioms Tidal.Projection.restore
#print axioms Tidal.Projection.identify
#print axioms Tidal.Projection.projected
#print axioms Tidal.Projection.foot_scale
#print axioms Tidal.Projection.foot_triad
#print axioms Tidal.Projection.defect_scale
#print axioms Tidal.Projection.defect_triad
#print axioms Tidal.Projection.gaps
#print axioms Tidal.Projection.strict
#print axioms Tidal.Projection.balanced
#print axioms Tidal.Projection.quiet_data
#print axioms Tidal.Projection.quiet_image
#print axioms Tidal.Projection.quiet
#print axioms Tidal.Projection.polarize
#print axioms Tidal.Projection.joint
#print axioms Tidal.Projection.axial
#print axioms Tidal.Projection.parameters
#print axioms Tidal.Projection.expansion
#print axioms Tidal.Projection.axial_cubic
#print axioms Tidal.Projection.rapid
#print axioms Tidal.Projection.uniform
#print axioms Tidal.Projection.visit
#print axioms Tidal.Projection.interval
#print axioms Tidal.Projection.late
#print axioms Tidal.Projection.product
#print axioms Tidal.Projection.recovery
#print axioms Tidal.Projection.evaluated
#print axioms Tidal.Projection.pole
#print axioms Tidal.Tetrad.Related.defect_eq
#print axioms Tidal.Tetrad.pole
#print axioms Tidal.Projection.sparse_eq
#print axioms Tidal.Projection.shape_scale
#print axioms Tidal.Projection.extremes
#print axioms Tidal.Projection.central
#print axioms Tidal.Projection.Ranked.radii
#print axioms Tidal.Projection.Ranked.axial
#print axioms Tidal.Projection.edge
#print axioms Tidal.Projection.centered
#print axioms Tidal.Projection.orient
#print axioms Tidal.Projection.concord
#print axioms Tidal.Projection.estimate_triad
#print axioms Tidal.Projection.magnitude_triad
#print axioms Tidal.Projection.Pair.between
#print axioms Tidal.Projection.Pair.read
#print axioms Tidal.Projection.noisy
#print axioms Tidal.Projection.exact_record
#print axioms Tidal.Projection.nearest
#print axioms Tidal.Tetrad.Related.shape
#print axioms Tidal.Tetrad.resolved
#print axioms Tidal.Tetrad.exact_shape
#print axioms Tidal.Tetrad.noisy_shape
#print axioms Tidal.Tangent.nilpotent
#print axioms Tidal.Tangent.part_shape
#print axioms Tidal.Tangent.equality
#print axioms Tidal.Tangent.inside
#print axioms Tidal.Tangent.complete
#print axioms Tidal.Tangent.sharp
#print axioms Tidal.Tangent.transfer
#print axioms Tidal.Tangent.extremum
#print axioms Tidal.Tangent.envelope
#print axioms Tidal.Tangent.quadratic
#print axioms Tidal.Tangent.transverse
#print axioms Tidal.Tangent.remainder
#print axioms Tidal.Tangent.reduce
#print axioms Tidal.Tangent.pointwise
#print axioms Tidal.Tangent.negligible
#print axioms Tidal.Tangent.radial_eq
#print axioms Tidal.Tangent.optimum
#print axioms Tidal.Tangent.radius
#print axioms Tidal.Tangent.q_path
#print axioms Tidal.Tangent.trial_limit
#print axioms Tidal.Tangent.optimal
#print axioms Tidal.Tangent.double
#print axioms Tidal.Tangent.sample_data
#print axioms Tidal.Tangent.formula
#print axioms Tidal.Tangent.example_ray
#print axioms Tidal.Tangent.classification
#print axioms Tidal.Tangent.arbitrarily_high
#print axioms Tidal.Tangent.missing
#print axioms Tidal.Tangent.counterexample
#print axioms Tidal.Isolation.bound
#print axioms Tidal.Isolation.analytic
#print axioms Tidal.Isolation.implicit
#print axioms Tidal.Isolation.rescale
#print axioms Tidal.Isolation.autonomous
#print axioms Tidal.Isolation.extension
#print axioms Tidal.Isolation.finite
#print axioms Tidal.Isolation.stationary
#print axioms Tidal.Isolation.coordinates
#print axioms Tidal.Isolation.angle
#print axioms Tidal.Isolation.length
#print axioms Tidal.Isolation.fields
#print axioms Tidal.Isolation.evaluate
#print axioms Tidal.Isolation.signal
#print axioms Tidal.Isolation.measured
#print axioms Tidal.Isolation.fast_zero
#print axioms Tidal.Isolation.bending
#print axioms Tidal.Isolation.changes
#print axioms Tidal.Isolation.Causal.extremes
#print axioms Tidal.Isolation.Causal.level
#print axioms Tidal.Isolation.extremes
#print axioms Tidal.Isolation.crossings
#print axioms Tidal.Isolation.contacts
#print axioms Tidal.Isolation.labels
#print axioms Tidal.Isolation.observers
#print axioms Tidal.Isolation.contacts_on
#print axioms Tidal.Isolation.visible
#print axioms Tidal.Isolation.local_finiteness
#print axioms Tidal.Photon.scale_mul
#print axioms Tidal.Photon.quadratic
#print axioms Tidal.Photon.vector_scale
#print axioms Tidal.Photon.bright
#print axioms Tidal.Photon.massive
#print axioms Tidal.Photon.represent
#print axioms Tidal.Photon.ascoli
#print axioms Tidal.Photon.rate_limit
#print axioms Tidal.Photon.rate
#print axioms Tidal.Photon.runs
#print axioms Tidal.Photon.unique
#print axioms Tidal.Photon.recoil_scale
#print axioms Tidal.Photon.change_bound
#print axioms Tidal.Photon.motion_bound
#print axioms Tidal.Photon.all_momenta
#print axioms Tidal.Photon.lipschitz
#print axioms Tidal.Photon.drift
#print axioms Tidal.Photon.axial_null
#print axioms Tidal.Photon.invariant
#print axioms Tidal.Photon.proper
#print axioms Tidal.Photon.massive_onto
#print axioms Tidal.Photon.realize
#print axioms Tidal.Photon.single
#print axioms Tidal.Photon.propagates
#print axioms Tidal.Photon.determined
#print axioms Tidal.Photon.joint
#print axioms Tidal.Photon.received
#print axioms Tidal.Photon.onto
#print axioms Tidal.Photon.live_iff
#print axioms Tidal.Photon.varying
#print axioms Tidal.Photon.positive_time
#print axioms Tidal.Photon.positive_end
#print axioms Tidal.Photon.triangular
#print axioms Tidal.Photon.slice_track
#print axioms Tidal.Photon.tube
#print axioms Tidal.Photon.sheet_massive
#print axioms Tidal.Photon.lift_final
#print axioms Tidal.Photon.forward
#print axioms Tidal.Photon.backward
#print axioms Tidal.Photon.plane_measure
#print axioms Tidal.Photon.area
#print axioms Tidal.Photon.measurable
#print axioms Tidal.Photon.assemble
#print axioms Tidal.Photon.preserves
#print axioms Tidal.Photon.punctured
#print axioms Tidal.Photon.follow
#print axioms Tidal.Photon.segment
#print axioms Tidal.Photon.full_segment
#print axioms Tidal.Photon.early_segment
#print axioms Tidal.Photon.same_finish
#print axioms Tidal.Photon.Segment.recover
#print axioms Tidal.Photon.finite_recover
#print axioms Tidal.Photon.terminal_recover
#print axioms Tidal.Photon.Segment.no_cost
#print axioms Tidal.Photon.Segment.exact
#print axioms Tidal.Photon.one_form
#print axioms Tidal.Photon.finite_exact
#print axioms Tidal.Photon.terminal_exact
#print axioms Tidal.Photon.finite_inverse
#print axioms Tidal.Photon.terminal_inverse
#print axioms Tidal.Photon.lifted
#print axioms Tidal.Photon.whole
#print axioms Tidal.Photon.smooth_family
#print axioms Tidal.Photon.jets
#print axioms Tidal.Photon.continuous_history
#print axioms Tidal.Photon.right
#print axioms Tidal.Photon.left
#print axioms Tidal.Photon.forward_continuous
#print axioms Tidal.Photon.inverse_continuous
#print axioms Tidal.Photon.forward_uniform
#print axioms Tidal.Photon.inverse_uniform
#print axioms Tidal.Mild.wall
#print axioms Tidal.Mild.derivative
#print axioms Tidal.Mild.lower
#print axioms Tidal.Mild.log_limit
#print axioms Tidal.Mild.dissipation
#print axioms Tidal.Mild.decreases
#print axioms Tidal.Mild.radial_lower
#print axioms Tidal.Mild.speed_sq
#print axioms Tidal.Mild.quiet
#print axioms Tidal.Mild.rest
#print axioms Tidal.Mild.angle
#print axioms Tidal.Memory.bounds
#print axioms Tidal.Memory.derivative
#print axioms Tidal.Memory.harmonic
#print axioms Tidal.Memory.compare
#print axioms Tidal.Memory.mixed
#print axioms Tidal.Memory.tail_bounds
#print axioms Tidal.Memory.dtail
#print axioms Tidal.Memory.weighted
#print axioms Tidal.Memory.contract
#print axioms Tidal.Bend.frequency_sq
#print axioms Tidal.Bend.difference
#print axioms Tidal.Bend.harmonic_bound
#print axioms Tidal.Bend.impulse
#print axioms Tidal.Bend.velocities
#print axioms Tidal.Bend.charge
#print axioms Tidal.Bend.residual_lower
#print axioms Tidal.Bend.charge_lower
#print axioms Tidal.Bend.envelope_lower
#print axioms Tidal.Bend.mass_le
#print axioms Tidal.Bend.slope_le
#print axioms Tidal.Bend.force_le
#print axioms Tidal.Bend.gain
#print axioms Tidal.Bend.near
#print axioms Tidal.Bend.roots
#print axioms Tidal.Bend.frequency_difference
#print axioms Tidal.Bend.slope_ratio
#print axioms Tidal.Bend.force_difference
#print axioms Tidal.Bend.variation_le
#print axioms Tidal.Bend.compare
#print axioms Tidal.Bend.rigidity
#print axioms Tidal.Bend.recover
#print axioms Tidal.Photon.Shape.reduced
#print axioms Tidal.Photon.reduced_recover
#print axioms Tidal.Photon.rest_injective
#print axioms Tidal.Photon.axial_injection
#print axioms Tidal.Photon.simple
#print axioms Tidal.Photon.two_sided
#print axioms Tidal.Photon.bijective
#print axioms Tidal.Photon.back_continuous
#print axioms Tidal.Photon.back_uniform
#print axioms Tidal.Photon.homeo_value
#print axioms Tidal.Photon.family_value
#print axioms Tidal.Optical.Travel.land_injective
#print axioms Tidal.Optical.Travel.injective
#print axioms Tidal.Optical.Travel.terminal
#print axioms Tidal.Optical.terminal_iff
#print axioms Tidal.Optical.Travel.scattering
#print axioms Tidal.Periods.fence
#print axioms Tidal.Periods.distance_of_bounded
#print axioms Tidal.Periods.winding
#print axioms Tidal.Periods.position_iff
#print axioms Tidal.Periods.finiteTravel_iff
#print axioms Tidal.Periods.geodesic_data
#print axioms Tidal.Periods.meridian_criterion
#print axioms Tidal.CausalMap.encode_live
#print axioms Tidal.CausalMap.encode_scale
#print axioms Tidal.CausalMap.left
#print axioms Tidal.CausalMap.right
#print axioms Tidal.CausalMap.live
#print axioms Tidal.CausalMap.conserved
#print axioms Tidal.CausalMap.uniform
#print axioms Tidal.CausalMap.massive
#print axioms Tidal.CausalMap.massive_end
#print axioms Tidal.CausalMap.unit_time
#print axioms Tidal.CausalMap.unit_end
#print axioms Tidal.CausalMap.deck
#print axioms Tidal.CausalMap.reverse_deck
#print axioms Tidal.CausalMap.area
#print axioms Tidal.CausalMap.punctured
#print axioms Tidal.CausalMap.exact_null
#print axioms Tidal.CausalMap.terminal_null
#print axioms Tidal.CausalMap.inverse_null
#print axioms Tidal.CausalMap.Family.homeomorphism
#print axioms Tidal.CausalMap.Family.preserves
#print axioms Tidal.CausalMap.Family.uniform
#print axioms Tidal.CausalMap.Family.limits
#print axioms Tidal.CausalMap.project_joint
#print axioms Tidal.CausalMap.quotient
#print axioms Tidal.CausalMap.cover
#print axioms Tidal.CausalMap.plane
#print axioms Tidal.CausalMap.torus
#print axioms Tidal.CausalMap.cylinder
#print axioms Tidal.MassShell.data_enter
#print axioms Tidal.MassShell.enter_data
#print axioms Tidal.MassShell.past_of_live
#print axioms Tidal.MassShell.live_of_past
#print axioms Tidal.MassShell.continuous_enter
#print axioms Tidal.MassShell.smooth
#print axioms Tidal.MassShell.positive
#print axioms Tidal.MassShell.frame
#print axioms Tidal.MassShell.metric
#print axioms Tidal.MassShell.parallel
#print axioms Tidal.MassShell.enter_scaled
#print axioms Tidal.MassShell.derivative
#print axioms Tidal.MassShell.last_time
#print axioms Tidal.MassShell.scaled_flow
#print axioms Tidal.MassShell.joint
#print axioms Tidal.MassShell.limit
#print axioms Tidal.MassShell.unique
#print axioms Tidal.MassShell.launched
#print axioms Tidal.MassShell.tend
#print axioms Tidal.MassShell.terminal
#print axioms Tidal.Tube.accidental
#print axioms Tidal.Tube.laws
#print axioms Tidal.Tube.bounded
#print axioms Tidal.Still.vanishes
#print axioms Tidal.Still.dw
#print axioms Tidal.Still.dpitch
#print axioms Tidal.Still.dslope
#print axioms Tidal.Still.dallowance
#print axioms Tidal.Still.dreserve
#print axioms Tidal.Still.limit
#print axioms Tidal.Still.tends
#print axioms Tidal.Still.area_wave
#print axioms Tidal.Still.squared
#print axioms Tidal.Still.transverse
#print axioms Tidal.Still.finite
#print axioms Tidal.Still.speed
#print axioms Tidal.Still.reach
#print axioms Tidal.Still.finite_close
#print axioms Tidal.Still.angle
#print axioms Tidal.Still.converges
#print axioms Tidal.Still.drag
#print axioms Tidal.Still.mixed
#print axioms Tidal.Still.polar_deriv
#print axioms Tidal.Still.polar
#print axioms Tidal.Still.amplified
#print axioms Tidal.Still.rigid
#print axioms Tidal.Still.distance_bound
#print axioms Tidal.Still.distance_deriv
#print axioms Tidal.Still.stationary
#print axioms Tidal.Still.interior
#print axioms Tidal.Still.unique
#print axioms Tidal.Still.pinned
#print axioms Tidal.Still.Lands.near
#print axioms Tidal.Still.Tracks.compact
#print axioms Tidal.Still.Tracks.lands
#print axioms Tidal.Still.Tracks.tendsto
#print axioms Tidal.Still.finite_near
#print axioms Tidal.Still.prescribe
#print axioms Tidal.Still.lands
#print axioms Tidal.Still.launch_iff
#print axioms Tidal.Still.continuous
#print axioms Tidal.Still.uniform
#print axioms Tidal.Still.launch_shift
#print axioms Tidal.Still.uniform_reverse
#print axioms Tidal.Still.range
#print axioms Tidal.Still.proper
#print axioms Tidal.Still.embedding
#print axioms Tidal.Impulses.finite_law
#print axioms Tidal.Impulses.final_periodic
#print axioms Tidal.Impulses.read_law
#print axioms Tidal.Impulses.accurate
#print axioms Tidal.Impulses.bracket
#print axioms Tidal.Impulses.interval
#print axioms Tidal.Impulses.distribution
#print axioms Tidal.Impulses.law
#print axioms Tidal.Impulses.periodic
#print axioms Tidal.Impulses.null
#print axioms Tidal.Impulses.generic
#print axioms Tidal.Impulses.cylinder_law
#print axioms Tidal.Impulses.full
#print axioms Tidal.Still.slow
#print axioms Tidal.AtRest.conjugate
#print axioms Tidal.AtRest.embedding
#print axioms Tidal.AtRest.reverse
#print axioms Tidal.AtRest.backward
#print axioms Tidal.AtRest.forward
#print axioms Tidal.AtRest.range
#print axioms Tidal.AtRest.specification
#print axioms Tidal.AtRest.actual
#print axioms Tidal.AtRest.arrives
#print axioms Tidal.AtRest.pinned
#print axioms Tidal.AtRest.period
#print axioms Tidal.AtRest.closed
#print axioms Tidal.AtRest.cylinder_range
#print axioms Tidal.AtRest.slow
#print axioms Tidal.AtRest.cyclic
#print axioms Tidal.AtRest.connections
#print axioms Tidal.AtRest.relation
#print axioms Tidal.AtRest.controls
#print axioms Tidal.AtRest.settles
#print axioms Tidal.AtRest.drift
#print axioms Tidal.AtRest.continuity
#print axioms Tidal.AtRest.undo
#print axioms Tidal.AtRest.inverse_eq
#print axioms Tidal.AtRest.uniform_forward
#print axioms Tidal.AtRest.uniform_inverse
#print axioms Tidal.AtRest.initial_embedding
#print axioms Tidal.AtRest.zero_section
#print axioms Tidal.AtRest.uniqueness
#print axioms Tidal.AtRest.back
#print axioms Tidal.AtRest.first
#print axioms Tidal.AtRest.last
#print axioms Tidal.AtRest.restore_eq
#print axioms Tidal.AtRest.torus
#print axioms Tidal.AtRest.characterize
#print axioms Tidal.Returns.virial_from
#print axioms Tidal.Returns.decay
#print axioms Tidal.Returns.continuous_decay
#print axioms Tidal.Returns.compact_decay
#print axioms Tidal.Passage.length_at_peak
#print axioms Tidal.Passage.curvature_gap
#print axioms Tidal.Passage.equator
#print axioms Tidal.Passage.recover_amplitude
#print axioms Tidal.Passage.amplitude_rate
#print axioms Tidal.Passage.normalized_scale
#print axioms Tidal.Passage.repeated_eq
#print axioms Tidal.Passage.projected
#print axioms Tidal.Passage.magnetic_row
#print axioms Tidal.Passage.amplitude_tensor
#print axioms Tidal.Passage.from_matrices
#print axioms Tidal.Replica.at_peak
#print axioms Tidal.Replica.Reference.amp_rate
#print axioms Tidal.Replica.recover
#print axioms Tidal.Replica.Copy.instantaneous
#print axioms Tidal.Passage.Peak.electric_check
#print axioms Tidal.Passage.Peak.agreement
#print axioms Tidal.Passage.agreement
#print axioms Tidal.Replica.Normal.agreement
#print axioms Tidal.Uniqueness.horizon_bound
#print axioms Tidal.Still.same
#print axioms Tidal.Mild.velocity_bound
#print axioms Tidal.Uniqueness.red_lower
#print axioms Tidal.Uniqueness.chord_factor
#print axioms Tidal.Scattering.mean_bounds
#print axioms Tidal.Scattering.dmean
#print axioms Tidal.Scattering.mean_zero
#print axioms Tidal.Scattering.FinalGauge.wave_bound
#print axioms Tidal.Scattering.FinalGauge.mean_identity
#print axioms Tidal.Scattering.FinalGauge.identity
#print axioms Tidal.Scattering.FinalGauge.relative
#print axioms Tidal.Memory.value
#print axioms Tidal.Quadrature.World.factorized
#print axioms Tidal.Quadrature.World.conserved
#print axioms Tidal.Quadrature.World.propagation
#print axioms Tidal.Quadrature.Solution.residual
#print axioms Tidal.Conservation.shear_rate
#print axioms Tidal.Conservation.polarizations
#print axioms Tidal.Geometry.Model.logarithms
#print axioms Tidal.Geometry.Model.Tw
#print axioms Tidal.Geometry.Model.Ty
#print axioms Tidal.Geometry.Model.Tu
#print axioms Tidal.Geometry.Model.Tz
#print axioms Tidal.Turn.Orbit.drift
#print axioms Tidal.Turn.Orbit.pos_later
#print axioms Tidal.Turn.Orbit.zero_later
#print axioms Tidal.Kinetic.Critical.nonneg
#print axioms Tidal.Kinetic.Critical.excess
#print axioms Tidal.Turn.Orbit.amplification
#print axioms Tidal.Turn.Orbit.amplitude
#print axioms Tidal.Mild.span_rate
#print axioms Tidal.Mild.divergent
#print axioms Tidal.Mild.width
#print axioms Tidal.Mild.Large.reserve
#print axioms Tidal.Mild.trade
#print axioms Tidal.Mild.Large.kinetic
#print axioms Tidal.Mild.potential
#print axioms Tidal.Mild.nonnegative
#print axioms Tidal.Mild.virial_bounds
#print axioms Tidal.Mild.compare
#print axioms Tidal.Mild.growth
#print axioms Tidal.Mild.polynomial
#print axioms Tidal.Returns.continued
#print axioms Tidal.Returns.chart_amp
#print axioms Tidal.Returns.entry_open
#print axioms Tidal.Returns.enter
#print axioms Tidal.Returns.compact_envelope
#print axioms Tidal.Returns.two_sided
#print axioms Tidal.Invariant.stretched
#print axioms Tidal.Invariant.timed
#print axioms Tidal.Pilot.Form.project
#print axioms Tidal.Pilot.Form.euclidean
#print axioms Tidal.Returns.chart_record
#print axioms Tidal.Returns.Given.initial
#print axioms Tidal.Returns.Given.unique
#print axioms Tidal.Returns.solve
#print axioms Tidal.Returns.active_iff
#print axioms Tidal.Returns.Given.behavior
#print axioms Tidal.Returns.Sample.law
#print axioms Tidal.Returns.extract_record
#print axioms Tidal.Returns.constant_record
#print axioms Tidal.Returns.Given.start
#print axioms Tidal.Returns.along
#print axioms Tidal.Returns.through_time
#print axioms Tidal.Returns.Initial.reconstruct
#print axioms Tidal.Returns.Initial.deriv
#print axioms Tidal.Returns.Evolves.smooth
#print axioms Tidal.Returns.Evolves.unique
#print axioms Tidal.Returns.entire_axis
#print axioms Tidal.Returns.Given.axis
#print axioms Tidal.Returns.one_pole
#print axioms Tidal.Invariant.factor_le
#print axioms Tidal.Invariant.cube
#print axioms Tidal.Invariant.geometry
#print axioms Tidal.Invariant.high
#print axioms Tidal.Invariant.absolute
#print axioms Tidal.Invariant.family
#print axioms Tidal.Invariant.on_slice
#print axioms Tidal.Invariant.compact
#print axioms Tidal.Pilot.Form.geobound
#print axioms Tidal.Pilot.Flight.geobound
#print axioms Tidal.Kinetic.critical
#print axioms Tidal.Kinetic.ode
#print axioms Tidal.Kinetic.Critical.bounds
#print axioms Tidal.Kinetic.Critical.range
#print axioms Tidal.Kinetic.Critical.weight
#print axioms Tidal.Kinetic.chain_bound
#print axioms Tidal.Kinetic.support
#print axioms Tidal.Kinetic.Critical.change
#print axioms Tidal.Kinetic.Critical.share
#print axioms Tidal.Kinetic.Critical.growth
#print axioms Tidal.Kinetic.trial
#print axioms Tidal.Kinetic.Trial.harmonic
#print axioms Tidal.Kinetic.Trial.upper
#print axioms Tidal.Kinetic.Critical.oscillation
#print axioms Tidal.Kinetic.Critical.counter
#print axioms Tidal.Kinetic.Critical.sharp
#print axioms Tidal.Kinetic.optimal
#print axioms Tidal.Kinetic.Critical.minimum
#print axioms Tidal.Kinetic.sharp
#print axioms Tidal.Returns.integral
#print axioms Tidal.Returns.prices
#print axioms Tidal.Returns.Initial.measured
#print axioms Tidal.Returns.Change.scales
#print axioms Tidal.Returns.Change.work
#print axioms Tidal.Returns.violation
#print axioms Tidal.Returns.short_counter
#print axioms Tidal.Returns.optimal_fraction
#print axioms Tidal.Semicircle.slopes
#print axioms Tidal.Semicircle.monotone
#print axioms Tidal.Semicircle.variation
#print axioms Tidal.Semicircle.cost
#print axioms Tidal.Semicircle.at_zero
#print axioms Tidal.Semicircle.Sector.spectrum
#print axioms Tidal.Semicircle.Sector.clock
#print axioms Tidal.Semicircle.principal
#print axioms Tidal.Semicircle.change
#print axioms Tidal.Semicircle.measured
#print axioms Tidal.Semicircle.Sector.sample
#print axioms Tidal.Semicircle.quadratic
#print axioms Tidal.Semicircle.rotated
#print axioms Tidal.Semicircle.model_light
#print axioms Tidal.Semicircle.model_rate
#print axioms Tidal.Semicircle.uniform
#print axioms Tidal.Semicircle.width
#print axioms Tidal.Semicircle.quarter
#print axioms Tidal.Semicircle.central
#print axioms Tidal.Semicircle.Sharp.physical
#print axioms Tidal.Snapshot.chosen
#print axioms Tidal.Snapshot.Fits.product
#print axioms Tidal.Snapshot.Fits.nonzero
#print axioms Tidal.Snapshot.Fits.recover
#print axioms Tidal.Snapshot.Fits.exact_data
#print axioms Tidal.Snapshot.Exposure.polar
#print axioms Tidal.Snapshot.Exposure.fit
#print axioms Tidal.Snapshot.Exposure.read
#print axioms Tidal.Snapshot.height
#print axioms Tidal.Snapshot.angles
#print axioms Tidal.Snapshot.area
#print axioms Tidal.Snapshot.strength
#print axioms Tidal.Snapshot.move
#print axioms Tidal.Snapshot.record
#print axioms Tidal.Snapshot.polar_data
#print axioms Tidal.Snapshot.reconstruct
#print axioms Tidal.Snapshot.rigidity
#print axioms Tidal.Snapshot.unique
#print axioms Tidal.Snapshot.unit
#print axioms Tidal.Snapshot.bearing
#print axioms Tidal.Snapshot.clock
#print axioms Tidal.Snapshot.slice
#print axioms Tidal.Snapshot.full_turn
#print axioms Tidal.Snapshot.event
#print axioms Tidal.Snapshot.onto
#print axioms Tidal.Snapshot.separation
#print axioms Tidal.Snapshot.Fits.denominator
#print axioms Tidal.Snapshot.factor
#print axioms Tidal.Snapshot.smooth_rotation
#print axioms Tidal.Snapshot.observed
#print axioms Tidal.Snapshot.invertible
#print axioms Tidal.Snapshot.shape
#print axioms Tidal.Snapshot.accuracy
#print axioms Tidal.Radial.chart_record
#print axioms Tidal.Radial.realizes_iff
#print axioms Tidal.Radial.active
#print axioms Tidal.Radial.wellposed
#print axioms Tidal.Radial.history
#print axioms Tidal.Radial.Realizes.history
#print axioms Tidal.Radial.one_reading
#print axioms Tidal.Radial.continuous
#print axioms Tidal.Radial.compact
#print axioms Tidal.Radial.existence
#print axioms Tidal.Radial.laws
#print axioms Tidal.Radial.population
#print axioms Tidal.Radial.zeros
#print axioms Tidal.Hodge.pairs
#print axioms Tidal.Hodge.reduce
#print axioms Tidal.Hodge.orientation
#print axioms Tidal.Hodge.flip
#print axioms Tidal.Hodge.swap
#print axioms Tidal.Hodge.reverse
#print axioms Tidal.Hodge.dual_value
#print axioms Tidal.Hodge.blocks
#print axioms Tidal.Hodge.Represents.hodge
#print axioms Tidal.Hodge.Represents.inner
#print axioms Tidal.Hodge.Represents.contractions
#print axioms Tidal.Hodge.alternating
#print axioms Tidal.Hodge.entries
#print axioms Tidal.Hodge.quadratic
#print axioms Tidal.SliceRank.squares
#print axioms Tidal.SliceRank.radial_pos
#print axioms Tidal.SliceRank.angular_pos
#print axioms Tidal.SliceRank.witness
#print axioms Tidal.SliceRank.Cubic.bound
#print axioms Tidal.SliceRank.rates
#print axioms Tidal.SliceRank.temporal
#print axioms Tidal.SliceRank.spatial_deriv
#print axioms Tidal.SliceRank.jacobian
#print axioms Tidal.SliceRank.selected
#print axioms Tidal.SliceRank.exceptions
#print axioms Tidal.SliceRank.cylinder
#print axioms Tidal.SliceRank.physical
#print axioms Tidal.SliceRank.patch
#print axioms Tidal.ClockLimit.positions
#print axioms Tidal.ClockLimit.readings
#print axioms Tidal.ClockLimit.normal
#print axioms Tidal.ClockLimit.flight
#print axioms Tidal.ClockLimit.regular
#print axioms Tidal.ClockLimit.match_time
#print axioms Tidal.ClockLimit.records
#print axioms Tidal.ClockLimit.bound
#print axioms Tidal.ClockLimit.crossing
#print axioms Tidal.ClockLimit.radial
#print axioms Tidal.ClockLimit.homogeneous
#print axioms Tidal.ClockLimit.clocks
#print axioms Tidal.ClockLimit.stable
#print axioms Tidal.ClockLimit.box
#print axioms Tidal.ClockLimit.controls
#print axioms Tidal.ClockLimit.initial
#print axioms Tidal.ClockLimit.enclosed
#print axioms Tidal.ClockLimit.variation
#print axioms Tidal.ClockLimit.short
#print axioms Tidal.ClockLimit.vanishing
#print axioms Tidal.ClockLimit.all_launches
#print axioms Tidal.ClockLimit.comoving
#print axioms Tidal.ClockLimit.observation
#print axioms Tidal.KasnerChart.reciprocal
#print axioms Tidal.KasnerChart.onto
#print axioms Tidal.KasnerChart.clock
#print axioms Tidal.KasnerChart.connections
#print axioms Tidal.KasnerChart.decomposition
#print axioms Tidal.KasnerChart.weights
#print axioms Tidal.KasnerChart.deck
#print axioms Tidal.KasnerChart.smooth_inverse
#print axioms Tidal.KasnerChart.differential
#print axioms Tidal.KasnerChart.pullback
#print axioms Tidal.KasnerChart.complete
#print axioms Tidal.Hodge.transport
#print axioms Tidal.Hodge.commutes
#print axioms Tidal.Hodge.killing
#print axioms Tidal.Hodge.normal_area
#print axioms Tidal.Hodge.transverse
#print axioms Tidal.Hodge.component
#print axioms Tidal.Hodge.oriented
#print axioms Tidal.Hodge.exterior
#print axioms Tidal.Hodge.rate
#print axioms Tidal.Arrivals.neighborhoods
#print axioms Tidal.Universal.losses
#print axioms Tidal.Universal.audience
#print axioms Tidal.Universal.Family.realize
#print axioms Tidal.Universal.Audience.reach
#print axioms Tidal.Universal.Selects.roster
#print axioms Tidal.Universal.Selects.pieces
#print axioms Tidal.Universal.Audience.dense
#print axioms Tidal.Universal.Selects.countable
#print axioms Tidal.Universal.replace
#print axioms Tidal.Universal.restore
#print axioms Tidal.Universal.see
#print axioms Tidal.Universal.Family.alternative
#print axioms Tidal.Universal.windows
#print axioms Tidal.Universal.digit_range
#print axioms Tidal.Universal.programme
#print axioms Tidal.Universal.blocks
#print axioms Tidal.Universal.approximate_digit
#print axioms Tidal.Universal.rich
#print axioms Tidal.Universal.Family.both
#print axioms Tidal.Universal.Rich.large
#print axioms Tidal.Universal.null
#print axioms Tidal.Universal.Family.residual_set
#print axioms Tidal.Realize.real_deriv
#print axioms Tidal.Realize.all_orders
#print axioms Tidal.Realize.Solved.jet_radius
#print axioms Tidal.Realize.Solved.analytic_result
#print axioms Tidal.Realize.analytic_prescription
#print axioms Tidal.Gauge.special_eq
#print axioms Tidal.Gauge.eigen_map
#print axioms Tidal.Spectral.calibration
#print axioms Tidal.Taub.Transition.decreasing
#print axioms Tidal.Taub.Transition.tests
#print axioms Tidal.Spectral.Sorted.ratios
#print axioms Tidal.Pencil.denom
#print axioms Tidal.Pencil.real
#print axioms Tidal.Passage.magnetic_formula
#print axioms Tidal.Geometry.Model.area
#print axioms Tidal.Geometry.Model.light
#print axioms Tidal.Dual.hyperboloid
#print axioms Tidal.Dual.pullback
#print axioms Tidal.Turn.Orbit.dT
#print axioms Tidal.Turn.Orbit.constraint
#print axioms Tidal.Turn.State.radial
#print axioms Tidal.Turn.Orbit.dh
#print axioms Tidal.Turn.Orbit.de
#print axioms Tidal.Frame.angle_unit
#print axioms Tidal.Meridian.dh
#print axioms Tidal.Meridian.dz
#print axioms Tidal.Turn.Orbit.Crossing.turn
#print axioms Tidal.Turn.Orbit.damp
#print axioms Tidal.Turn.Orbit.dV
#print axioms Tidal.Turn.Orbit.simple
#print axioms Tidal.Turn.phase_eq
#print axioms Tidal.Turn.Orbit.amp_eq
#print axioms Tidal.Turn.Orbit.Crossing.bound
#print axioms Tidal.Turn.impulse
#print axioms Tidal.Turn.arc_estimate
#print axioms Tidal.Turn.scalar_change
#print axioms Tidal.Turn.recover
#print axioms Tidal.Turn.shape_inverse
#print axioms Tidal.Turn.phase_bound
#print axioms Tidal.Turn.impulse_bound
#print axioms Tidal.Turn.identity
#print axioms Tidal.Turn.scalar_deriv
#print axioms Tidal.Shadow.gain_eq
#print axioms Tidal.Shadow.energy_step
#print axioms Tidal.Turn.characteristic
#print axioms Tidal.Surge.speed_upper
#print axioms Tidal.Tides.physical_eq
#print axioms Tidal.Rigidity.trace_quad
#print axioms Tidal.Replica.Copy.pseudoscalar
#print axioms Tidal.Taub.Profile.volume
#print axioms Tidal.Taub.Profile.frame
#print axioms Tidal.Shadow.Regular.era_clock
#print axioms Tidal.Transverse.Strong.lipschitz
#print axioms Tidal.Transverse.Window.local_estimate
#print axioms Tidal.Transverse.Window.close
#print axioms Tidal.Transverse.near_step
#print axioms Tidal.Transverse.Strong.step
#print axioms Tidal.WordEnergy.cylinder
#print axioms Tidal.Entropy.typical
#print axioms Tidal.Timing.limit
#print axioms Tidal.Taub.Transition.falling
#print axioms Tidal.Sharp.transverse
#print axioms Tidal.Sharp.sharp_position
#print axioms Tidal.Sharp.sharp_ratio
#print axioms Tidal.Sharp.combined
#print axioms Tidal.Cutoff.log_scale
#print axioms Tidal.Duration.bound
#print axioms Tidal.Duration.lower_time
#print axioms Tidal.Pilot.Form.sq
#print axioms Tidal.Still.rest
#print axioms Tidal.Still.compare
#print axioms Tidal.Principal.projector
#print axioms Tidal.Principal.weights
#print axioms Tidal.Principal.gain_eq
#print axioms Tidal.Instant.decompose
#print axioms Tidal.Instant.strict
#print axioms Tidal.Precision.geodesic
#print axioms Tidal.Guard.protects
#print axioms Tidal.Letter.Span.read_ratio
#print axioms Tidal.Balance.threshold_top
#print axioms Tidal.Balance.pool_lower
#print axioms Tidal.Balance.series_lower
#print axioms Tidal.Balance.density
#print axioms Tidal.Balance.first_edge
#print axioms Tidal.Balance.high_edge
#print axioms Tidal.Balance.low_edge
#print axioms Tidal.Balance.Bundle.room_bound
#print axioms Tidal.Balance.small_density
#print axioms Tidal.Balance.clip_lower
#print axioms Tidal.Balance.lower_side
#print axioms Tidal.Balance.upper_side
#print axioms Tidal.Balance.Bundle.cap
#print axioms Tidal.Ranks.excursion_prob
#print axioms Tidal.Ranks.cubic
#print axioms Tidal.Scattering.FinalGauge.wave_support
#print axioms Tidal.Scattering.FinalGauge.wave_square
#print axioms Tidal.Scattering.coupled
#print axioms Tidal.Scattering.impulse
#print axioms Tidal.Scattering.FinalGauge.local_error
#print axioms Tidal.Scattering.correction
#print axioms Tidal.ImpulseLimit.current
#print axioms Tidal.ImpulseLimit.uniform
#print axioms Tidal.ImpulseLimit.drive_normal
#print axioms Tidal.ImpulseLimit.error
#print axioms Tidal.ImpulseLimit.decreasing
#print axioms Tidal.ImpulseLimit.approximation
#print axioms Tidal.ImpulseLimit.observes
#print axioms Tidal.ImpulseLimit.identifies
#print axioms Tidal.ImpulseLimit.stability
#print axioms Tidal.ImpulseLimit.physical
