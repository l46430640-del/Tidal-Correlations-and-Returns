import Tidal.Replica.Impulse
import Tidal.Replica.Normal
import Tidal.Passage.Agreement
import Tidal.Passage.Projection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Passage

/-- The derivative is taken along the physical normal at a fixed label.
The logarithmic volume element is the clock. -/
def push (s : Model) (T x : ℝ) :=
  deriv (fun u => s.pi (u,x) 0 0) T/s.sum (T,x)

def intensity (s : Model) (T x : ℝ) :=
  √(2/3*Optics.electric (s.physical (T,x)))/(s.theta (T,x))^2

def recovered (s : Model) (scale T x : ℝ) :=
  measuredAmplitude (s.U (T,x)/scale) (push s T x) (intensity s T x)
    (Optics.balance (s.physical (T,x)))

theorem at_peak (ht : r.o.a < t)
    (hc : ∀ᶠ T in 𝓝 (r.clock t), Copy s r (r.time T) x ∧ r.clock r.o.a < T)
    (hh : tilt (r.o.s t) (r.angle x) = 0) :
    push s (r.clock t) x = acceleration r.o t (r.angle x) ∧
    intensity s (r.clock t) x = curvature r.o t (r.angle x) := by
  have h := hc.self_of_nhds.1
  have he := Reference.left ht.le
  rw [he] at h
  have hd := (axial_rate ht.le hh).2.1
  have hv := hd
  rw [← he] at hv
  have hu : (fun T => s.pi (T,x) 0 0) =ᶠ[𝓝 (r.clock t)]
      axial r.o (r.angle x) ∘ r.time := by
    filter_upwards [hc] with T hu
    have ha := hu.1.axial
    simp only [Reference.site,Reference.right hu.2.le] at ha
    exact ha
  refine ⟨?_,?_⟩
  · rw [push,((hv.comp _ (Reference.time_own ht)).congr_of_eventuallyEq hu).deriv,
      acceleration,hd.deriv]
    change _ = _/tr (r.polar t x).rates
    rw [he,h.sum,← div_eq_mul_inv,← div_mul_eq_div_div]
    rfl
  · exact (h.peak_curved hh).2.symm.trans
      ((h.peak_curved hh).1.trans (reading ht.le hh).symm)

theorem Reference.amp_rate (ht : r.o.a < t) (hh : tilt (r.o.s t) (r.angle x) = 0) :
    HasDerivAt (fun T => log (r.o.amp (r.time T))/2)
      (acceleration r.o t (r.angle x)/curvature r.o t (r.angle x)) (r.clock t) := by
  have hu := Reference.left ht.le
  have hd := amplitude_rate ht.le hh
  rw [← hu] at hd
  have hv := hd.comp _ (Reference.time_own ht)
  rw [hu,mul_comm (r.o.n t),mul_inv_cancel_right₀ (r.o.npos ht.le).ne'] at hv
  exact hv

theorem recover (ht : r.o.a < t)
    (hc : ∀ᶠ T in 𝓝 (r.clock t), Copy s r (r.time T) x ∧ r.clock r.o.a < T)
    (hh : tilt (r.o.s t) (r.angle x) = 0) :
    recovered s (exp (r.F/2)) (r.clock t) x = r.o.amp t ∧
    HasDerivAt (fun T => log (r.o.amp (r.time T))/2)
      (push s (r.clock t) x/intensity s (r.clock t) x) (r.clock t) := by
  have h := hc.self_of_nhds.1
  have he := Reference.left ht.le
  rw [he] at h
  obtain ⟨ha,hb⟩ := at_peak ht hc hh
  rw [recovered,ha,hb]
  constructor
  · change measuredAmplitude (s.U (r.site t x)/_) _ _ (Optics.balance (s.physical (r.site t x))) = _
    rw [h.normal_ratio,h.length,mul_div_cancel_left₀ _ (exp_pos _).ne']
    exact recover_amplitude ht.le hh
  · exact Reference.amp_rate ht hh

theorem Normal.agreement (h : Normal s r x) {z : Shadow.Train}
    (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    let f := fun i => Zoom.pivot z i (r.angle x)
    let g := fun i => (3*Optics.balance (s.physical (r.site (f i) x))+1)*push s (r.clock (f i)) x
    (∀ᶠ i in atTop, recovered s (exp (r.F/2)) (r.clock (f i)) x = r.o.amp (f i) ∧
      |g i - 2| ≤ 8*err z i) ∧ Tendsto g atTop (𝓝 2) := by
  intro f g
  have ht := escapes z ha
  have hh : ∀ᶠ i in atTop, recovered s (exp (r.F/2)) (r.clock (f i)) x = r.o.amp (f i) ∧
      g i = product z.o (f i) (r.angle x) := by
    filter_upwards [peaks z ha, ht.eventually h.local_copy,
      ht.eventually (eventually_gt_atTop r.o.a),ht.eventually h] with i hi hc hu hv
    have hm := hi.tilt_zero
    rw [hr] at hm
    refine ⟨(recover hu hc hm).1,?_⟩
    unfold g product
    rw [hr,hv.normal_ratio,(at_peak hu hc hm).1]
  refine ⟨?_,(Passage.agreement z (peaks z ha)).congr' (hh.mono fun _ hv => hv.2.symm)⟩
  filter_upwards [peaks z ha,hh] with i hi hv
  exact ⟨hv.1,hv.2.symm ▸ hi.agreement⟩

/-- One matrix in the marked frame suffices, including at the equator.
No Killing length, calibration of time, or derivative of the record enters the two readings. -/
theorem Copy.instantaneous (h : Copy s r t x) (ht : r.o.a < t)
    (hh : tilt (r.o.s t) (r.angle x) = 0) :
    let w := s.physical (r.site t x)
    inverseSquare w = (r.o.amp t)⁻¹ ∧
    HasDerivAt (fun T => log (r.o.amp (r.time T))/2) (projector w 0 0) (r.clock t) := by
  intro w
  have hp : w = ((↑(r.units s^2):ℂ) • Surge.observation r.o t (r.angle x)) := by
    rw [Complex.ofReal_pow]; exact h.physical
  obtain ⟨hi,he⟩ := from_matrices ht.le hh (pow_ne_zero _ (r.positive s).ne') hp
  refine ⟨hi,?_⟩
  rw [he]
  exact Reference.amp_rate ht hh

end
end Tidal.Replica
