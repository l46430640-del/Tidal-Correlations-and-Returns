import Tidal.Projection.Polarize

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

theorem axial (p : Fast s v σ) (h : MRead s m (diag X Y Z')) (hx : Guard.Fits X Y Z') :
    CRead s (fun i => mixed (turn (v i) (m i))/(power (turn (v i) (m i)):ℂ)) (-Z') ∧
    Read s (fun i => power (turn (v i) (m i)^2)/power (turn (v i) (m i))) (ns Z') ∧
    Read s (fun i => 1/power (turn (v i) (m i))) 0 ∧
    ∀ᶠ i in s.u, power (turn (v i) (m i)) ≠ 0 := by
  have hm := p.reduce h
  rw [sheet p.light] at hm
  have hp : total (wave σ (X-Y)) ≠ 0 := by
    rw [total_wave p.light]
    exact mul_ne_zero (by norm_num) (ns_pos.mpr (sub_ne_zero.mpr hx.distinct)).ne'
  have hn := p.reduce (h.mul h)
  rw [Guard.mul_diag,sheet p.light] at hn
  have hw : wave σ (X*X-Y*Y) = (-Z') • wave σ (X-Y) := by
    rw [show X*X-Y*Y = (-Z')*(X-Y) by rw [hx.zero]; ring]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [wave] <;> ring
  rw [hw] at hn
  have ht : MRead s (fun i => ((amp (v i)^2:ℝ):ℂ) • (turn (v i) (m i))^2)
      ((-Z') • wave σ (X-Y)) := by
    apply hn.congr
    filter_upwards [p.timelike] with i hi
    simp only [attenuate,turn,Gauge.rotate (Boost.orthogonal hi),sq]
  have hi := p.inverse.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hi
  obtain ⟨ha,hb,hc⟩ := joint (m := fun i => turn (v i) (m i)) hm ht hp hi
  rw [show ns (-Z') = ns Z' by simp [ns_eq]] at hb
  refine ⟨ha,hb,hc,?_⟩
  filter_upwards [hm.power.nonzero hp] with i he
  rw [attenuate,power_smul] at he
  exact right_ne_zero_of_mul he

theorem original_traces (p : Fast s v σ) (h : MRead s m (diag X Y Z')) :
    CRead s (fun i => invariant (turn (v i) (m i))) (X^2+Y^2+Z'^2) ∧
    CRead s (fun i => third (turn (v i) (m i))) (X^3+Y^3+Z'^3) := by
  refine ⟨(quadratic_read h).congr ?_,(cubic_read h).congr ?_⟩
  all_goals
    filter_upwards [p.timelike] with i hi
    simp only [Precision.invariant,Critical.third,turn,Gauge.rotate (Boost.orthogonal hi),
      Matrix.trace_mul_cycle,Boost.orthogonal hi,one_mul]

end
end Tidal.Projection
