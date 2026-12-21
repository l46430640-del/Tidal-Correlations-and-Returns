import Tidal.Meridian.Polar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}
open AreaWave Amplify
variable {r d : Polar} {l : ℝ}

def lightRate (r : Polar) := -r.n + r.D^2/(2*r.n)

set_option maxHeartbeats 600000 in
theorem law (hr : r.valid) (hd : 0 < r.D) (l : ℝ) (i : Fin 6) :
    change r r.flow (lightRate r) i + sign i * change r r.turn 0 i =
    r.n * force (image l r) i := by
  obtain ⟨hn,he,hu⟩ := hr
  have hb : exp (2*(log r.D-log r.n)-log 2) = r.D^2/(2*r.n^2) := density hn hd l
  rw [image,force_pack,hb]
  fin_cases i <;>
    simp [change,lightRate,dq,sign,pack,Polar.flow,Polar.turn,Polar.bend] <;>
    field_simp <;> ring_nf
  linear_combination -he + (r.P^2+r.J^2)*hu

end
end Tidal.Meridian
