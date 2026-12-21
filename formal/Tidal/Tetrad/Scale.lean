import Tidal.Tetrad.Dials
import Tidal.Sundial.Both

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

/-- Observable clock fields in the units of the observer. A is
the remaining time and B is the time to the later sample. -/
def Accurate (N : Mat) (fast : Prop) (L ε A B : ℝ) :=
  Rest.usable N ∧ (fast ↔ L ≤ Rest.gain N) ∧
  |1/Rest.gain N-(if fast then 0 else 1)| ≤ ε ∧
  |Rest.time N/A-1| ≤ ε ∧ |Rest.time N/B-1| ≤ ε ∧
  0 < A-B ∧ A-B ≤ 2*ε*A

variable {o : Orbit} {γ : ℝ → ℝ} {w : ℝ → Velocity}
  {d c u L ε A B : ℝ} {fast : Prop}

theorem rescale (h : Related K (Instant.matrix o γ w t) N)
    (hr : Sundial.Result o γ w fast L c t u)
    (hε : exp (-(c*Flux.Xi (o.T t))) ≤ ε)
    (hA : A = Duration.left o γ w t / K)
    (hB : B = (Particle.proper o γ w u-Particle.proper o γ w t)/K) :
    Accurate N fast L ε A B := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hr
  have hp : 0 < K := h.1
  have ha := pos_of_mul_pos_right (h₆.trans_le h₇) (mul_nonneg two_pos.le (exp_pos _).le)
  have he : A-B = Duration.left o γ w u/K := by
    rw [hA,hB,← sub_div,Duration.left,Duration.left]
    congr 1
    ring
  rw [Accurate,h.usable,h.dials.1,h.dials.2,he,hA,hB,div_div_div_cancel_right₀ hp.ne',
    div_div_div_cancel_right₀ hp.ne',← mul_div_assoc]
  exact ⟨h₁,h₂,h₃.trans hε,h₄.trans hε,h₅.trans hε,div_pos h₆ hp,
    div_le_div_of_nonneg_right
      (h₇.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε two_pos.le) ha.le)) hp.le⟩

theorem change_time {κ : ℝ} (hd : 0 < d) (h₁ : 4 < T) (h₂ : 4*|κ| ≤ T) :
    exp (-(d*Flux.Xi T)) ≤ exp (-(d/8*Flux.Xi (T+κ))) := by
  have he := Instant.compare_area (Y := T+κ) h₁ (by linarith [neg_le_abs κ])
    (by linarith [le_abs_self κ])
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he hd.le])

end
end Tidal.Tetrad
