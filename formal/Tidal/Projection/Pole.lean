import Tidal.Projection.Five

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

variable {d : Readout.Reading} {a : ℝ}

structure Pole (M : Mat) (d : Readout.Reading) (a : ℝ) : Prop where
  cubic : third (foot M) ≠ 0
  positive : 0 < magnitude M
  predicted : 0 < recover d
  error : |magnitude M/recover d-1| ≤ a
  segment : ∀ V t, Ray M V t → V = foot M ∧ Critical.order V = 3 ∧
    Tendsto (fun u : ℝ => (u:ℂ)^3 * special (Critical.along V t u))
      (𝓝[>] 0) (𝓝 (6*third V^2/invariant M^3))
  maximum : ∀ (D : ℝ → Guard.Reports) (P : ℝ → Mat), Critical.Worst D M P →
    Tendsto (fun u => u^3*(‖special (P u)-special M‖/‖special M‖)) (𝓝[>] 0) (𝓝 (magnitude M))

theorem pole (hd : d.From M) (hr : Ray M V t) (hs : 1 < ‖special M‖)
    (he : |defect M d.fast| ≤ a) (ha : a < 1) : Pole M d a := by
  have hs' := norm_pos_iff.mp (zero_lt_one.trans hs)
  have hf : third M ≠ 0 :=
    fun hu => hs' (by simp [special,show Matrix.trace (M^3) = 0 from hu])
  obtain ⟨hn,hp,hg⟩ := positive hd hf (he.trans_lt ha)
  refine ⟨hn,hp,hg,by rwa [evaluated hd hf],?_,?_⟩
  · intro W z hw
    have hv := identify hw
    rw [hv] at hn
    have ho : Critical.order W = 3 := if_neg hn
    refine ⟨hv.symm,ho,?_⟩
    simpa only [ho,Critical.coefficient,Critical.scaled,if_neg hn,Critical.along,
      Critical.normal,Complex.ofReal_zero,zero_mul,neg_zero,zero_smul,sub_zero] using hw.limit
  intro D P hw
  rw [magnitude,identify hr]
  exact Critical.relative hr hw hs'

end
end Tidal.Projection
