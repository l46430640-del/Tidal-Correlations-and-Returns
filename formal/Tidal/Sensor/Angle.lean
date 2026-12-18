import Tidal.Sensor.Sign

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open Tidal.Frame Spectral

/-- The sign between the two marks puts the unpaired radius between
the other two. Equality at either end is harmless. -/
theorem middle {I J u v w : ℂ} {p : ℝ} (h : Split I J u v w)
    (hv : 0 < ‖v‖) (hw : ‖v‖ < ‖w‖) (ho : 0 < p*(w/v).im)
    (hs : 0 ≤ p*(Pencil.index I J).im) : Sorted I J u v w := by
  let z := w/v
  have hn := norm_pos_iff.mp hv
  have hw' : z*v = w := div_mul_cancel₀ _ hn
  have hu : u = -(1+z)*v := by linear_combination h.sum+hw'
  have hx : Cuts.X z = (‖w‖/‖v‖)^2 := by rw [Cuts.X,Complex.normSq_eq_norm_sq,norm_div]
  have hy : Cuts.Y z = (‖u‖/‖v‖)^2 := by
    rw [Cuts.Y,Complex.normSq_eq_norm_sq,hu,norm_mul,norm_neg,mul_div_cancel_right₀ _ hv.ne']
  have hx' : 1 < Cuts.X z := hx.symm ▸ one_lt_pow₀ ((one_lt_div hv).mpr hw) (by decide)
  have he : Pencil.index I J = Cuts.S z := by
    rw [h.index_eq,hu,← hw',Cuts.normalize hn hx']
  rw [he,Cuts.factor] at hs
  have hd := Cuts.nonpole hx'
  have hm : 0 < Cuts.X z*Cuts.Y z+Cuts.X z+Cuts.Y z := by
    have : 0 ≤ Cuts.Y z := Complex.normSq_nonneg _
    have : 0 < Cuts.X z := zero_lt_one.trans hx'
    positivity
  have hp : 0 ≤ (Cuts.X z-Cuts.Y z)*(Cuts.Y z-1) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 27/4*(p*z.im)*(Cuts.X z-1)*
        (Cuts.X z*Cuts.Y z+Cuts.X z+Cuts.Y z)/(Cuts.D z)^3 from
      div_pos (mul_pos (mul_pos (mul_pos (by norm_num) ho) (sub_pos.mpr hx')) hm) (by positivity))
    exact hs.trans_eq (by ring)
  have hi : 1 ≤ Cuts.Y z ∧ Cuts.Y z ≤ Cuts.X z := by
    rcases mul_nonneg_iff.mp hp with ha|ha
    · exact ⟨sub_nonneg.mp ha.2,sub_nonneg.mp ha.1⟩
    exact (hx'.not_ge ((sub_nonpos.mp ha.1).trans (sub_nonpos.mp ha.2))).elim
  rw [hx,hy] at hi
  rw [← one_pow 2] at hi
  exact ⟨h,(one_le_div hv).mp ((sq_le_sq₀ zero_le_one (by positivity)).mp hi.1),
    (div_le_div_iff_of_pos_right hv).mp ((sq_le_sq₀ (by positivity) (by positivity)).mp hi.2)⟩

end Sensor

namespace Sensor
open Tidal.Frame Spectral Sharp
variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ}
  {t θ : ι → ℝ} {X : Core s.K} {n D h z : s.K}
  {u v w : ι → ℂ} {r : ι → ℝ}

theorem sorted (p : View s a j X t θ h z) (hz : z ≠ 0)
    (m : Sample s (atPoint a t θ) n X.H D X.P h z)
    (hp : ∀ᶠ i in s.u, 0 ≤ signal (atPoint a t θ i)) (l : Modes s a j X t θ h z r u v w) :
    ∀ᶠ i in s.u, Sorted (quad (data (atPoint a t θ i))) (cubic (data (atPoint a t θ i)))
      (u i) (v i) (w i) := by
  have hc := p.sweep.circle (p.sweep.radius_eq p.unit)
  have hb := base_ne p.sweep
  have hn : side X.H X.P h z X.β ≠ 0 := mul_ne_zero hb hc.base
  have hh := (m.rP.mul m.rz).mul (l.high.left.div l.low.left hn).2
  have ho : 0 < X.P*z*(side X.H X.P h z X.α/side X.H X.P h z X.β).im := by
    rw [side,side,mul_div_mul_left _ _ hb,← Pencil.mu,hc.imag,← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos (p.sweep.direction hz) (sub_pos.mpr hc.gap)) (mul_pos hc.pos hc.unit)
  filter_upwards [hp,hh.positive ho,l.low.left.nonzero hn,
    read_lt l.low.left l.high.left (third_gap p.sweep p.unit)] with i hi h' he h''
  exact middle (l.split i) (norm_pos_iff.mpr he) h'' h' hi

end Sensor

end
end Tidal.Letter
