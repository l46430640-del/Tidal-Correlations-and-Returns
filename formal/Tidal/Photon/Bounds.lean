import Tidal.Photon.Tracks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {s : ℝ}

def recoil (a m : ℝ) := √(a^2 + 4*m^2)

theorem recoil_scale (a m : ℝ) : |a| * gain m = recoil a (|a| * m) := by
  unfold recoil Scattering.gain
  rw [mul_pow,sq_abs,show a^2 + 4*(a^2*m^2) = a^2*(1+4*m^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]

theorem oscillation (h₀ : o.a = 0) (hs : 0 ≤ s) (ht : 0 ≤ t) {K : ℝ} {f : ℝ → ℝ}
    (hf : ∀ r ≥ 0, ∃ d, HasDerivAt f d r ∧ |d| ≤ K*o.R r) :
    |f s - f t| ≤ K*|horizon o s - horizon o t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm,abs_sub_comm (horizon o s)]
    exact this ht hs (le_of_not_ge hst)
  rw [abs_of_nonpos (sub_nonpos.mpr ((Optical.strict h₀).monotoneOn hs ht hst))]
  have he : |f s - f t| ≤ -(K*horizon o s) - -(K*horizon o t) := by
    apply variation (g := fun r => -(K*horizon o r)) hst
    intro r hr
    have hu := hs.trans hr.1
    obtain ⟨d,hd,hb⟩ := hf r hu
    exact ⟨_,_,hd,((dhorizon h₀ hu).const_mul _).neg,by simpa using hb⟩
  exact he.trans_eq (by ring)

theorem axial (h₀ : o.a = 0) (hs : 0 ≤ s) (ht : 0 ≤ t) (c : ℝ) (z : Space) :
    |angle o c z.1 s - angle o c z.1 t| ≤ |horizon o s - horizon o t| := by
  have hp := flies h₀ (marks o c z.1) z.1.2
  apply (oscillation h₀ hs ht (K := 1) (f := angle o c z.1) ?_).trans (one_mul _).le
  exact fun r hr => ⟨_,hp.angular hr,by rw [one_mul]; exact (speed_lt _ (back_good (h₀.le.trans hr)) _).le⟩

def swing (g : FinalGauge o c) (a m : ℝ) :=
  recoil a m * (o.n o.a*o.h o.a) + |m*g.wave|

theorem gauge_value (g : FinalGauge o c) (c' : Space) (r : ℝ) :
    mechanical g (Optical.phase o c c' r) =
      g.transverse (c'.1.1 0) (c'.1.1 1) (ray o c c'.1) r :=
  (g.canonical _ _ _ _).symm

theorem change_bound (h₀ : o.a = 0) (hs : 0 ≤ s) (ht : 0 ≤ t) (g : FinalGauge o c)
    (a : ℝ) (z : Space) :
    |mechanical g (scale |a| (Optical.phase o c z s)) -
     mechanical g (scale |a| (Optical.phase o c z t))| ≤
      recoil a (|a| * z.1.1 0) * (o.n o.a*o.h o.a) * |horizon o s-horizon o t| := by
  have hp : Flight o (mark o c (z.1.1 0) (z.1.1 1)) (ray o c z.1) := flies h₀ _ _
  rw [momentum_scale,momentum_scale,gauge_value,gauge_value,← mul_sub,abs_mul,abs_abs,
    ← recoil_scale,mul_assoc |a|,mul_assoc |a|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply oscillation h₀ hs ht
  intro r hr
  obtain ⟨d,hd,he⟩ := g.derivative hp hr
  refine ⟨_,hd,he.trans ?_⟩
  rw [mul_right_comm]
  have hu := h₀.le.trans hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (o.n_le le_rfl hu) (o.h_le le_rfl hu) (o.hpos hu).le (o.npos le_rfl).le)
    (sqrt_nonneg _)) (o.rpos hu).le

end
end Tidal.Photon
