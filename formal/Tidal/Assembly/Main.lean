import Tidal.Assembly.Choose
import Tidal.Assembly.Adaptive
import Tidal.Assembly.Joint
import Tidal.Assembly.Automatic
import Tidal.Assembly.Refined
import Tidal.Assembly.Risk
import Tidal.Assembly.Slips
import Tidal.Assembly.Slope
import Tidal.Assembly.Slow
import Tidal.Assembly.Frequencies
import Tidal.Assembly.Targets
import Tidal.Assembly.Attainment
import Tidal.Assembly.Threshold
import Tidal.Assembly.Timing
import Tidal.Pattern.Signals
import Tidal.Percentile.Distribution

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

/-- One family of time series per arm, indexed by the local expansion and
launch. Every pair can be realized, including comparisons outside the sets
of ordinary perturbations. -/
structure Assembly.Evidence {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
    (N : Assembly δ d C σ u S) (w : ℕ → ℕ → ℝ) : Prop extends N.Aligned w where
  copies : ∀ c l m x y, N.Copies c l m x y
  ordinary : N.Ordinary w
  percentiles : N.Percentiles
  distribution : N.Distribution
  information : N.Information
  forecast : ∀ l B, ∀ η > 0, N.Forecast l B η
  early : N.OnePair
  budgets : N.Budgets
  frontier : N.Frontier
  threshold : N.Threshold
  minimax : N.Minimax
  delay : N.Delay
  upper : N.Upper
  marginal : N.Marginal
  refined : N.Refined
  lower : N.Lower
  paired : N.Paired
  exactLoss : N.ExactLoss
  tripleLoss : N.TripleLoss
  fork : N.Fork
  priority : N.Priority
  bracket : N.Bracket
  distance : N.Distance
  obstruction : N.Obstruction
  dates : N.Targets
  jointRule : N.Joint
  universal : N.Universal
  autonomous : N.Autonomous
  guessing : N.Guessing
  optimal : N.Optimal
  forecastLaw : N.ForecastLaw
  sharpLoss : N.SharpLoss
  replay : N.Replay
  unavoidable : N.Unavoidable
  memory : N.MemoryLimit
  recorded : N.Recorded
  storage : N.Storage
  digital : N.Digital
  simulation : N.Simulation
  emulation : N.Emulation
  equivalent : N.Equivalent
  automatic : N.Automatic
  alternatives : N.ComparisonBounds
  bands : N.Bands
  slope : N.Slope
  allowance : ∀ α ∈ Ioo (0:ℝ) (1/2), N.Allowance 1 α
  percent : N.Allowance 1 (1/100)
  steps : N.Steps
  readout : N.Readout
  sharp : ∀ l i,
    Sensor.Exposed (N.west l) i (π/2) ∧ Sensor.Exposed (N.east l) i (3*π/2)
  ambiguity : N.Ambiguity w
  risks : N.Risks
  exceptions : N.Exceptions
  slips : N.Slips
  alarms : N.Alarms
  patterns : N.Patterns
  counts : N.Precision
  limits : N.Limits
  timings : N.Timings
  lag : N.Lag

variable {δ : ℝ} {w : ℕ → ℕ → ℝ}

theorem exists_assembled_letter_for (hδ : 0 < δ) (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Selection.selected C σ u ∧
        volume S = volume (Selection.selected C σ u) ∧
        ∃ N : Assembly δ d C σ u S, N.Evidence w ∧
          ∃ (E : Set ℝ) (he : E ⊆ S), IsCompact E ∧ 0 < volume E ∧ Echo.Thick E ∧
            Echo.Uniform E (Selection.record u) ∧ N.Comparison E he := by
  obtain ⟨d,C,h⟩ := exists_assembly_for hδ hw
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp ((Scale.vanishing.eventually_le_const
    (by norm_num : (0:ℝ) < 1/100000)).and (Scale.calibrated C))
  obtain ⟨u,σ,ht,ha,hr,S,hm,⟨K,hk,hc,hp⟩,hs,hv,N,h,hsamp,hrun⟩ := h (max A A₀)
  obtain ⟨ht,ht'⟩ := max_le_iff.mp ht
  obtain ⟨hd,hcal⟩ := h₀ _ ht'
  have hf := (h.available hk).family (nonempty_of_measure_ne_zero hp.ne')
  obtain ⟨E,he,hc,hp,ho,hq⟩ := Echo.select hf (hk.trans hs) hc hp
  have hcount := h.precision ((hcal u σ le_rfl hf).restrict hs) hd
  have hdelay := h.delay hcount hm hs hf
  have hpaired := h.paired hcount hm hs hf
  have hexact := hpaired.exactLoss hm
  have hlag := h.lag hcount hm
  have hupper := h.upper hlag hm hs hf
  have hrates := h.refined hcount hlag hm hs hf
  have hprep := h.prepares hm hs hf
  have hj := h.joint hprep hcount hlag
  have hu := hlag.universal ha.buffer hprep hcount
  have hbells := hu.autonomous
  have hguess := hlag.guessing ha.buffer hprep hcount
  have hopt := hlag.optimal ha.buffer hprep hcount hm
  have htriple := h.tripleLoss hcount hm hs hf
  have hreplay := h.replay ha.buffer hm hs hf
  have hvolume := hp.trans_le (measure_mono (he.trans hk))
  have hfork := h.fork hcount hm hs hf
  have hb := h.bracket hcount hm hs hf
  have hd' := hb.distance hm
  have hrec := h.recorded ha.buffer hm hs hf hd'.obstruction hexact
  have hcomp := h.comparisonBounds hbells hreplay hd'.obstruction hvolume
  have hdig := h.digital ha.buffer hm hs hf
  have hsim := h.simulation ha.buffer hm hs hf hdig
  have hem := h.emulation ha.buffer hm hs hf
  have heq := h.equivalent hsim hem
  exact ⟨u,σ,ht,ha,hr,S,hm,hs,hv,N,
    ⟨h,h.copies,h.ordinary,h.percentiles,h.distribution,h.information hsamp,
      fun l B _ => N.forecast l B,h.one_pair,N.budgets,h.frontier hlag hm hs hf,
      h.threshold hlag hm hs hf,h.minimax hcount hm hs hf,hdelay,
      hupper,hupper.marginal,hrates,hdelay.lower hm,hpaired,hexact,
      htriple,hfork,hfork.priority hm,
      hb,hd',hd'.obstruction,h.identify hprep,hj,hu,hbells,hguess,hopt,
      h.forecastLaw hopt heq hd'.obstruction htriple hm hvolume,
      h.sharpLoss ha.buffer hm hs hf hd'.obstruction htriple hreplay,
      hreplay,hreplay.unavoidable hexact hm,h.memory ha.buffer hm hs hf hdelay,
      hrec,h.storage hrec hcomp hbells hvolume,hdig,hsim,hem,heq,
      h.automatic hu,hcomp,
      h.bands hj hexact hvolume,
      h.slope hj hd'.obstruction hexact hvolume,
      fun _ ha => h.allowance hbells hguess hd'.obstruction hexact hvolume ha,
      h.percent_allowance hbells hguess hexact hvolume,h.steps hguess heq hd'.obstruction hexact hvolume,
      h.readout hrun,h.exposed,h.ambiguity hcount,h.risks,h.exceptions,
      h.slips hm hs hf,h.alarms,h.patterns,hcount,h.limits hcount,h.timings hcount,hlag⟩,
    E,he.trans hk,hc,hp,ho,hq,h.comparison _ ((he.trans hk).trans hs) hc ho hp hq⟩

theorem exists_assembled_letter (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Selection.selected C σ u ∧
        volume S = volume (Selection.selected C σ u) ∧
        ∃ N : Assembly δ d C σ u S, N.Evidence (fun j => Recurrence.power j) ∧
          ∃ (E : Set ℝ) (he : E ⊆ S), IsCompact E ∧ 0 < volume E ∧ Echo.Thick E ∧
            Echo.Uniform E (Selection.record u) ∧ N.Comparison E he :=
  exists_assembled_letter_for hδ (fun _ => Recurrence.power_mem (Nat.cast_nonneg _))

end
end Tidal.Letter
