import Tidal.Cost.Distance

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

variable {ι : Type} {l : Filter ι} {s : Scale ι} {b : Train}
  {t : ι → ℝ} {j : ι → ℕ} {C δ : ℝ} {p : ℝ → Plane} {a : Mark}

theorem invariant_units {r : Polar} {v : Velocity} {ℓ : ℝ}
    (hr : r.valid) (hv : v.unit) :
    ‖Precision.invariant (Boost.rest r ℓ v)‖ =
      (1/(2*ℓ)^2)^2 * (2*‖quad (data r)‖) := by
  have ha : Precision.invariant (turn v (A r)) = 2*quad (data r) := by
    rw [Precision.invariant,turn,Gauge.rotate (Boost.orthogonal hv),Matrix.trace_mul_cycle,
      Boost.orthogonal hv,one_mul,A,(invariants _ (Tides.trace _)).1]
    rfl
  have he : Boost.rest r ℓ v = Spectral.factor r ℓ • turn v (A r) := by
    rw [Boost.rest,physical_eq hr,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [he,Precision.invariant_smul,ha,norm_mul,norm_pow,factor_norm hr,
    norm_mul,Complex.norm_ofNat]

/-- Cancellation in the absolute error: both powers of the twist
in the relative radius disappear against the quadratic trace. -/
theorem trace_units {u : ℝ} (hu : b.o.a ≤ u) (hv : (Particle.velocity b.o a p u).unit) :
    let M := imageAt b a p u
    Precision.radius M * ‖Precision.invariant M‖ * b.o.R u ^ 4 =
      (Precision.radius M / Optics.amp (Particle.velocity b.o a p u)^4) *
        ‖quad (data (sampleAt b p u))‖ / (8 * packet b.o a p u ^ 4) := by
  have hl : lapse b.o u (p u 0) = b.o.R u * base b.o u (p u 0) := by
    rw [lapse,Frame.base]; ring
  have hv' : Optics.amp (Particle.velocity b.o a p u) = base b.o u (p u 0)/packet b.o a p u := by
    change 1/(packet b.o a p u/base b.o u (p u 0)) = _
    rw [one_div,inv_div]
  have hw : 0 < packet b.o a p u := W_pos _ _ _ (back_good hu)
  have hb := base_pos hu (p u 0)
  have hR := b.o.rpos hu
  intro M
  have he : ‖Precision.invariant M‖ = (1/(2*lapse b.o u (p u 0))^2)^2 *
      (2*‖quad (data (sampleAt b p u))‖) := invariant_units (pose_valid hu _) hv
  rw [he,hl,hv']
  field_simp
  ring

theorem read_product (w : Traveller b.o a p C) (r : Visit s b j t C)
    (he : ∀ᶠ i in s.u, event (sampleAt b p (t i))) :
    ∃ x > 0, Read s (fun i => let M := imageAt b a p (t i)
      Precision.radius M * ‖Precision.invariant M‖ * b.o.R (t i) ^ 4) x := by
  obtain ⟨low,hc⟩ : ∃ low : Bool, ∀ᶠ i in s.u, cut low (sampleAt b p (t i)) := by
    rcases s.u.em (fun i => passage (sampleAt b p (t i))) with hp|hp
    · exact ⟨true,hp⟩
    exact ⟨false,(he.and hp).mono fun _ hi => hi.1.resolve_left hi.2⟩
  obtain ⟨x,h,z,n,hv,hm,hr⟩ := r.read p
  obtain ⟨m,hp,hw⟩ := w.energy hr hr.initial
  obtain ⟨_,hf⟩ := w.boost hr hr.initial
  obtain ⟨hz,hy,_,_,hq⟩ := Visit.calibrate hv hf.timelike low hc
  obtain ⟨D,hD⟩ := Precision.model_of hm hv.sweep hf (r.light p) hz hy hq hc
  have ht := Precision.strength hm hv.sweep (options low _ _) hy
  have ha := Precision.common_pos hv.sweep hm.unit_sq
  have hd := hD.positive
  have hu : mate low x.α x.β ≠ chosen low x.α x.β := by
    have hj := hv.sweep.gaps.1.trans hv.sweep.gaps.2
    cases low
    · exact hj.ne
    exact hj.ne'
  have hb := abs_pos.mpr (sub_ne_zero.mpr hu)
  refine ⟨_,?_,((hD.limit.mul ht).div (((Read.two s).mul (Read.four s)).mul (hw.pow 4))
    (by positivity)).congr ?_⟩
  · positivity
  filter_upwards [r.starts,hf.timelike] with i hi hv'
  rw [show (2:ℝ)*4 = 8 by norm_num]
  exact (trace_units hi.active hv').symm

end
end Tidal.Cost
