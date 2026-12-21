import Tidal.Snapshot.Fit
import Tidal.Snapshot.Area
import Tidal.Returns.Projection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

open Geometry Quadrature Replica
variable {g f : Model} {q : Orbit} {T U : ℝ}

theorem exposure (hc : Copy g (Returns.base o κ c θ) t x) :
    let a := θ+exp κ*x
    let M := g.physical (Landing.clock o κ t,x)
    Exposure M (pose o t a) (gain g.K κ o t a) √(o.e t) := by
  let a := θ+exp κ*x
  have ht : o.a ≤ t := hc.1
  have he := Surge.positive ht
  have hp := g.positive
  have hl := lapse_pos ht a
  have hv := pose_valid ht a
  have hd : 0 < gain g.K κ o t a := by unfold gain; positivity
  refine ⟨?_,hd,hv,sqrt_pos.mpr (o.φpos ht),sqrt_pos.mpr he,sq_sqrt he.le⟩
  change g.physical ((Returns.base o κ c θ).site t x) =
    (gain g.K κ o t a:ℂ) • Surge.factored (pose o t a)
  rw [hc.physical,Surge.factored_eq hv hl,smul_smul,← Complex.ofReal_mul,
    gain,div_mul_cancel₀ _ (by positivity),Complex.ofReal_pow]
  simp only [Returns.base,Reference.units,zero_div,exp_zero,mul_one]
  rfl

theorem polar_data (hc : Copy g (Returns.base o κ c θ) t x) :
    let M := g.physical (Landing.clock o κ t,x)
    choose M ≠ 0 ∧ ∃ σ : ℝ, σ^2 = 1 ∧ decode M = readAt o t (θ+exp κ*x) g.K κ σ := by
  have h := exposure hc
  exact ⟨h.polar.1,h.read⟩

end
end Tidal.Snapshot
