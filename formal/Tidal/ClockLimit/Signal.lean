import Tidal.ClockLimit.Match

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

/-- At the very same elapsed proper time, in the axes of the pure boost
from the marked frame. No exceptional normal or launch is removed. -/
theorem records (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (d : Bool) {K : Set Launch} (hK : IsCompact K) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ K, ∀ t ∈ Icc s.A B, ∃ w ≥ s.A,
      elapsed (change s (hY n)) d b w = elapsed s d b t ∧ |w-t| < ε ∧
      dist (signal (change s (hY n)) d b w) (signal s d b t) < ε := by
  let R := fun n b t => ∃ w ≥ s.A, elapsed (change s (hY n)) d b w = elapsed s d b t ∧
    |w-t| < ε ∧ dist (signal (change s (hY n)) d b w) (signal s d b t) < ε
  suffices H : ∀ᶠ n in atTop, ∀ z ∈ band s K B, R n z.1 z.2 from
    H.mono fun _ hi b hb t ht => hi (b,t) ⟨hb,ht⟩
  apply compact (hK.prod isCompact_Icc)
  rintro ⟨b,t⟩ ⟨_,ht⟩
  let L := (atTop : Filter ℕ) ×ˢ 𝓝[band s K B] (b,t)
  have hf : Tendsto Prod.fst L atTop := tendsto_fst
  have hg : Tendsto Prod.snd L (𝓝 (b,t)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hb := continuous_fst.continuousAt.tendsto.comp hg
  have hu := continuous_snd.continuousAt.tendsto.comp hg
  have hm : ∀ᶠ z in L, z.2 ∈ band s K B := tendsto_snd.eventually eventually_mem_nhdsWithin
  have he : ∀ᶠ z in L, s.A ≤ z.2.2 := hm.mono fun _ hz => hz.2.1
  obtain ⟨w,hw,hq⟩ := match_time hY ha d hf hb hu he ht.1
  have hv := tensors hY ha d hf hb hw (hq.mono fun _ h => h.1) ht.1
  have hv' := tensors (s := s) (Y := fun _ => s.g) (fun _ => s.solution)
    (Prescription.reflexive s.g s.A) d hf hb hu he ht.1
  have hx := (hw.dist hu).eventually (gt_mem_nhds (show dist t t < ε by simpa using hε))
  have hy := (hv.dist hv').eventually (gt_mem_nhds
    (show dist (signal s d b t) (signal s d b t) < ε by simpa using hε))
  filter_upwards [hx,hy,hq] with z hx hy h
  exact ⟨w z,h.1,h.2,by rwa [← Real.dist_eq],hy⟩

end
end Tidal.ClockLimit
