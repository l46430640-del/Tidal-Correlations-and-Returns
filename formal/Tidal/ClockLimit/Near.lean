import Tidal.ClockLimit.Time
import Tidal.ClockLimit.Common

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall
variable (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
  (d : Bool) {n : ι → ℕ} (hn : Tendsto n l atTop)
  {a : ι → Launch} (hb : Tendsto a l (𝓝 b))
  {u : ι → ℝ} (hu : Tendsto u l (𝓝 t)) (he : ∀ᶠ i in l, s.A ≤ u i) (ht : s.A ≤ t)

include ha hn hb hu he ht in
theorem joint :
    Tendsto (fun i => input (change s (hY (n i))) d (a i) (u i)) l (𝓝 (input s d b t)) := by
  have h := positions hY ha d hn hb hu he ht
  have hf := tendsto_pi_nhds.mp h
  exact (continuous_fst.continuousAt.tendsto.comp hb).prodMk_nhds ((hf 1).prodMk_nhds
    (readings hY ha hn (hu.prodMk_nhds (hf 0))))

include ha hn hb hu he ht in
theorem hands :
    Tendsto (fun i => clockRate (change s (hY (n i))) d (a i) (u i)) l
      (𝓝 (clockRate s d b t)) :=
  (rate_continuous s d).continuousAt.tendsto.comp (joint hY ha d hn hb hu he ht)

include ha hn hb hu he ht in
theorem tensors :
    Tendsto (fun i => signal (change s (hY (n i))) d (a i) (u i)) l
      (𝓝 (signal s d b t)) := by
  apply tendsto_pi_nhds.mpr; intro j
  apply tendsto_pi_nhds.mpr; intro k
  exact ((tide_continuous s d).matrix_elem j k).continuousAt.tendsto.comp
    (joint hY ha d hn hb hu he ht)

include ha hn hb in
theorem rates (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Icc s.A B,
      dist (clockRate (change s (hY (n i))) d (a i) t) (clockRate s d b t) < ε := by
  apply compact isCompact_Icc
  intro v hv
  let L := l ×ˢ 𝓝[Icc s.A B] v
  have hf : Tendsto Prod.fst L l := tendsto_fst
  have ht' : Tendsto Prod.snd L (𝓝 v) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hv' : ∀ᶠ i in L, s.A ≤ i.2 := tendsto_snd.eventually
    (eventually_mem_nhdsWithin.mono fun _ hx => hx.1)
  have h' := hands hY ha d (hn.comp hf) (hb.comp hf) ht' hv' hv.1
  have h'' := hands (Y := fun _ => s.g) (fun _ => s.solution)
    (Prescription.reflexive s.g s.A) d (hn.comp hf) (tendsto_const_nhds (x := b)) ht' hv' hv.1
  exact (h'.dist h'').eventually (gt_mem_nhds (show dist (clockRate s d b v)
    (clockRate s d b v) < ε by simpa only [dist_self] using hε))

end
end Tidal.ClockLimit
