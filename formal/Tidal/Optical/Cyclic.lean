import Tidal.Optical.Profile
import Tidal.Optical.Density

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

theorem ratios (ht : o.a ≤ t) (x : ℝ) :
    base o t x ^ 2 / U o t x ^ 2 = o.φ t*(back o t).F x^2 ∧
    base o t x ^ 2 / V o t x ^ 2 = o.φ t := by
  have hr := o.rpos ht
  have hx := root_pos (o.s t) x
  rw [Duration.base_sq ht,Sky.F,U,V,← root_sq]
  simp only [back]
  constructor <;> field_simp

variable (hp : Flight o (mark o c m k) p) (ht : 0 ≤ t)
include hp ht

theorem proper_rate :
    rate o (fun u => p u 0) (velocity o (mark o c m k) p) t =
    o.R t / (back o t).W (mark o c m k) (p t 0) (p t 1) * base o t (p t 0)^2 := by
  have hb := base_pos (hp.zero.le.trans ht) (p t 0)
  simp only [rate,← light,velocity,frameAt]
  field_simp

theorem angular_rate : angleRate o (fun u => p u 0) (velocity o (mark o c m k) p) t =
    o.R t / (back o t).W (mark o c m k) (p t 0) (p t 1) * p t 1 := by
  rw [angleRate,proper_rate hp ht]
  have hb := base_pos (hp.zero.le.trans ht) (p t 0)
  simp only [velocity,frameAt]
  field_simp

theorem cyclic (l : ℝ) (q : Plane) :
    let w := sample o c t l m k (p t 0) (p t 1) q
    let θ := fun s => p s 0
    let u := velocity o (mark o c m k) p
    firstRate o c θ u t = o.R t / √(square w) * first w ∧
    secondRate o θ u t = o.R t / √(square w) * second w := by
  have hs := hp.zero.le.trans ht
  have hu := U_pos o t (p t 0)
  have hv := V_pos hs (p t 0)
  obtain ⟨ea,eb⟩ := ratios hs (p t 0)
  dsimp only
  rw [firstRate,secondRate,proper_rate hp ht,angular_rate hp ht,first_at,second_at,energy_at]
  generalize (back o t).W (mark o c m k) (p t 0) (p t 1) = W
  simp only [velocity,frameAt]
  change _* (m / _ / _ - _ * _ / _) - _ = _ ∧ _
  constructor
  · rw [mul_sub (o.φ t),mul_left_comm (o.φ t) m,← ea,
      show o.φ t*(shear o c t (p t 0)*(back o t).L (mark o c m k) (p t 0)) =
        (base o t (p t 0)^2/V o t (p t 0)^2) * (_*_) by rw [eb]]
    ring
  rw [← eb]
  ring

theorem work (l : ℝ) (q : Plane) {r : ℝ} (hr : r*l = o.R t) :
    rate o (fun u => p u 0) (velocity o (mark o c m k) p) t =
    r • action form energy field (sample o c t l m k (p t 0) (p t 1) q) := by
  have hs := hp.zero.le.trans ht
  rw [proper_rate hp ht,Duration.base_sq hs,density (safe hs ..),height_at,energy_at]
  change _ = r * (l / _ * (o.R t*o.φ t*_))
  rw [← mul_assoc r,← mul_div_assoc,hr]

end
end Tidal.Optical
