import Tidal.MotionPeak.Derivative
import Tidal.Surge.Ratio
import Tidal.Location.Focus

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

open Tides
variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ B : ℝ}
    {t θ v d : ι → ℝ} {r : ι → Polar} {x : Core s.K} {n H D P L h z b u w : s.K}

theorem central_signal (p : Sample s r n H D P h z) (hv : Read s v u) :
    Read s (fun i => signal (r i) (v i)) (P*h) := by
  simpa only [zero_mul,add_zero] using! (p.rP.mul p.rh).add ((p.rJ.mul p.rz).mul hv)

theorem central_slope (p : Sample s r n H D P h z) (hv : Read s v u) (hd : Read s d w) :
    Read s (fun i => slope (r i) (v i) (d i)) ((P*z)^2) := by
  have hb := p.rC.sub (p.rh.mul p.rJ)
  have hh := ((((p.rP.mul p.rz).add (hb.mul hv)).pow 2).sub (p.rC.pow 2)).add
    ((p.rC.mul hb).mul ((Read.one s).sub (hv.pow 2)))
  simpa only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    sub_zero,add_zero] using! hh.add ((p.rJ.mul p.rz).mul (hd.sub (p.rn.mul hv)))

theorem outer_slope (p : Far s r n H D P L h) (hv : Read s v u) (hd : Read s d w) :
    Read s (fun i => slope (r i) (v i) (d i)) (-(h*L)^2) := by
  have hb := p.rC.sub (p.rh.mul p.rJ)
  have hh := ((((p.rP.mul p.rz).add (hb.mul hv)).pow 2).sub (p.rC.pow 2)).add
    ((p.rC.mul hb).mul ((Read.one s).sub (hv.pow 2)))
  simpa only [sub_self,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    zero_sub,add_zero] using! hh.add ((p.rJ.mul p.rz).mul (hd.sub (p.rn.mul hv)))

theorem nonvanishing (e : Prior s a j C) (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i))
    (p : Far s (atPoint a t θ) n H D P L h) : 0 < P^2+L^2 := by
  obtain ⟨_,m⟩ := (now e).next.base
  apply (sq_pos_of_ne_zero m.sweep.nz).trans_le
  apply (m.P.pow 2).le ((p.rP.pow 2).add (p.rJ.pow 2))
  filter_upwards [ht] with i hi
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (Surge.drops (active hi) (arc_slot hi).2)

/-- At a stationary point in the saturated part of the sweep the
second derivative of minus twice the log length is strictly negative. -/
theorem negative (e : Prior s a j C) (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i))
    (p : Far s (atPoint a t θ) n H D P L h) (hv : Read s v u) (hd : Read s d w)
    (hy : ∀ᶠ i in s.u, signal (atPoint a t θ i) (v i) = 0) :
    ∀ᶠ i in s.u, slope (atPoint a t θ i) (v i) (d i) < 0 := by
  have hc : h ≠ 0 := by rcases p.sign with h|h <;> simp [h]
  have he := ((p.rP.mul p.rh).add ((p.rJ.mul p.rz).mul hv)).eq (Read.zero _) hy
  have hp : P = 0 := (mul_eq_zero.mp (by simpa using he : P*h = 0)).resolve_right hc
  have hm := nonvanishing e ht p
  rw [hp,zero_pow (by decide : 2 ≠ 0),zero_add] at hm
  have ha := (outer_slope p hv hd).neg
  rw [neg_neg,mul_pow] at ha
  exact (ha.positive (mul_pos (sq_pos_of_ne_zero hc) hm)).mono fun _ hi => neg_pos.mp hi

end
end Tidal.MotionPeak
