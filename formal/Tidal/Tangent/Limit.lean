import Tidal.Tangent.Trial
import Tidal.Tangent.Negligible

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

variable {D : ℝ → Guard.Reports} {P : ℝ → Mat}
variable (h : Ray M V t) (hf : Critical.third V = 0) (hw : TangentShape V (part V))
  (w : Worst D M P)
include h hf hw w

/-- The straight segment has a simple pole. The worst reports move on
the square-root scale along the tangent hyperplane and have a double pole. -/
theorem optimal :
    Tendsto (fun s => impact M (P s) s) (𝓝[>] 0) (𝓝 (gain M (part V) t)) := by
  let H := direction M (part V) t
  have hh : Optimal M V (part V) t H := optimum h hw
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ),
      weight (M-path V H t s) = (1-s)*clearance M := by
    filter_upwards [Critical.small,narrow t] with s hs ht
    exact radius h hh hs.1 hs.2.1 ht
  have hl := (negligible h hf (tends V H t) (he.mono fun _ hi => hi.le)).add
    (trial_limit h hw hh)
  simp only [sub_add_cancel,zero_add] at hl
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hb := ((hz.div_const 2).const_sub 1).pow 2
  rw [zero_div,sub_zero,one_pow] at hb
  have hconst : Tendsto (fun _ : ℝ => gain M (part V) t) (𝓝[>] 0)
      (𝓝 (gain M (part V) t)) := tendsto_const_nhds
  have hu := (negligible h hf (converges h w) (w.mono fun _ hi => hi.2.1)).add
    (hconst.div hb one_ne_zero)
  rw [zero_add,div_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [he,w] with s hi hp
    exact mul_le_mul_of_nonneg_left
      (hp.2.2.2 _ ((D s).tides _ (allowed h hh s)) hi.le) (sq_nonneg s)
  filter_upwards [Critical.small,w] with s hs hp
  have hi : leading V (part V) (P s) s ≤ gain M (part V) t/(1-s/2)^2 :=
    envelope h hw hs.1 hs.2 hp.2.1
  simp only [Pi.div_apply]
  linarith only [hi]

end
end Tidal.Tangent
