import Tidal.Optical.Phase
import Tidal.Scattering.Slope
import Tidal.Duration.Proper

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

structure Travel (o : Orbit) (l : ℝ) : Prop where
  zero : o.a = 0
  limit : Tendsto (horizon o) atTop (𝓝 l)

namespace Travel
variable (h : Travel o l)
include h

theorem left (ht : 0 ≤ t) : 0 < l - horizon o t := by
  have hs := h.zero.le.trans ht
  exact pos_of_mul_pos_right ((o.rpos hs).trans_le (area_bound h.zero h.limit ht)) (o.npos hs).le

theorem positive : 0 < l := by
  simpa [horizon,primitive] using h.left le_rfl

theorem bound {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ t ≥ 0, ∃ v, HasDerivAt f v t ∧ |v| ≤ K*o.R t) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
      ∀ t ≥ 0, |f t-limUnder atTop f| ≤ K*(l-horizon o t) := by
  obtain ⟨z,hz,hb⟩ := horizon_bound h.zero h.limit hf
  rw [hz.limUnder_eq]
  exact ⟨hz,hb⟩

theorem angle_limit {a : Mark} (hp : Flight o a p) :
    Tendsto (fun t => p t 0) atTop (𝓝 (limUnder atTop (fun t => p t 0))) ∧
      ∀ t ≥ 0, |p t 0-limUnder atTop (fun t => p t 0)| ≤ l-horizon o t := by
  simpa only [one_mul] using h.bound (f := fun u => p u 0) (K := 1) (fun s hs =>
    ⟨_,hp.angular hs,by rw [one_mul]; exact (speed_lt a (back_good (h.zero.le.trans hs)) (p s)).le⟩)

omit h in
theorem base_bound (ht : o.a ≤ t) (x : ℝ) :
    base o t x ≤ √(o.R o.a*o.h o.a^2*(o.R o.a+2*o.h o.a)) := by
  apply le_sqrt_of_sq_le
  rw [Duration.base_sq ht]
  have hi := (sqrt_le_iff.mp ((phi_le ht).trans (o.h_le le_rfl ht))).2
  exact mul_le_mul (mul_le_mul (o.R_le le_rfl ht) hi (o.φpos ht).le (o.rpos le_rfl).le)
    ((F_le ht x).trans (add_le_add (o.R_le le_rfl ht)
      (mul_le_mul_of_nonneg_left (o.h_le le_rfl ht) two_pos.le)))
    (F_pos _ (back_good ht)).le (mul_nonneg (o.rpos le_rfl).le (sq_nonneg _))

theorem proper {θ : ℝ → ℝ} {v : ℝ → Velocity} (u : Geodesic o θ v) :
    Tendsto (Particle.proper o θ v) atTop (𝓝 (Duration.stop o θ v)) ∧
    ∀ t ≥ 0, |Duration.left o θ v t| ≤
      √(o.R o.a*o.h o.a^2*(o.R o.a+2*o.h o.a)) * (l-horizon o t) := by
  have he (s) (hs : 0 ≤ s) := h.zero.le.trans hs
  have hd (s) (hs : 0 ≤ s) : |rate o θ v s| ≤
      √(o.R o.a*o.h o.a^2*(o.R o.a+2*o.h o.a))*o.R s := by
    rw [abs_of_pos (u.rate_pos hs),rate,mul_comm]
    apply (div_le_self (lapse_pos (he s hs) _).le (Velocity.spatial (u.unit _ hs)).1).trans
    rw [← light]
    exact mul_le_mul_of_nonneg_left (base_bound (he s hs) _) (o.rpos (he s hs)).le
  obtain ⟨hh,hb⟩ := h.bound (fun t ht => ⟨_,u.dproper ht,hd t ht⟩)
  exact ⟨hh,fun s hs => by rw [Duration.left,abs_sub_comm]; exact hb s hs⟩

end Travel

end
end Tidal.Optical
